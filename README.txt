Certificates for unit-distance graphs in the Minkowski plane
with regular 14-, 18-, 20-, 22- and 24-gon norms.

The 16-gon files are a different record: doi:10.5281/zenodo.23724265.

Filenames are prefixed by the polygon. The graph hash in the paper is the
hash of G_graph.txt, not of G.json.

n14_G_graph.txt
n14_G_tri.cnf
n14_G_tri.drat
n14_G_tri.lrat
  225 vertices, 1176 edges. Triangle 0, 158, 186.

n18_G_graph.txt
n18_G_tri.cnf
n18_G_tri.drat
n18_G_tri.lrat
  612 vertices, 3042 edges. Triangle 525, 582, 610.
  DRAT 1355604349 bytes.
  LRAT 1503274894 bytes.

n20_G_graph.txt
n20_G_tri.cnf
n20_G_tri.drat
n20_G_tri.lrat
  1861 vertices, 11615 edges. Triangle 547, 568, 582.
  DRAT 6002775922 bytes.
  LRAT 6797768876 bytes.

n22_G_graph.txt
n22_G_tri.cnf
n22_G_tri.drat
n22_G_tri_opt.drat
n22_G_tri.lrat
  5577 vertices, 40603 edges. Triangle 2222, 2225, 2795.
  This is the graph formalised in Lean.
  Original DRAT 2411499188 bytes.
  n22_G_tri_opt.drat is the checked core-lemma DRAT, 812850208 bytes.
  LRAT 2305010264 bytes, produced from that core-lemma file.

n24_G_graph.txt
n24_G_tri.cnf
n24_G_tri_opt.drat
n24_G_tri.lrat
  1296 vertices, 8616 edges. Triangle 869, 884, 902.
  n24_G_tri_opt.drat is the core-lemma DRAT, 5472492911 bytes.
  The original DRAT (17377116364 bytes) was deleted. Only the prefix
  14a4bdad14fd798d of its SHA-256 is known. The checked proof is the
  core-lemma file.
  LRAT 16878314761 bytes.

SHA-256, as printed in the paper:

n14_G_graph.txt
daf4940e495e25ddc11d9e69c83359b9ce861411efb12b78040e4773b20d812d
n14_G_tri.cnf
f6b4a6cbe41b9317e6f911846038479cb8dcfc36e5f07caf9680b4218faad8c2
n14_G_tri.drat
fdad3a3b3935d26697e3f2306ca4f67d7f7778d538dfb5a79d45518cc512d9d8
n14_G_tri.lrat
e45c4ef18c58be8657726013de4920448ad8b867e6c54bb0d7420bab85f6550a

n18_G_graph.txt
e1ff14fe72aae17b4a59a65ff3df8731c797ad512baa00491f9808f05f0b41bd
n18_G_tri.cnf
1ee31b5aae0e5f477f438445100357c5ed28c630839d8fb82a6d7ce29611a8d3
n18_G_tri.drat
466e536e36e92ad5013266c30ec1bed591f7928feb4a706b31f18f2e95f675ae
n18_G_tri.lrat
815b3e55ccde0e1fa03b98fb6913058b68a0d8c228583965069f0052ee24e5d4

n20_G_graph.txt
e20e6618b4c401a0da7c09f2ec461fca18fab44b7e34032cc4e471e4f82f9c06
n20_G_tri.cnf
cd1c0cbefa7ad40d456edfbcb1eabaf03f73e1d918e9ac20147a3e990fb4161d
n20_G_tri.drat
b94be8e6564dac30dfef8e67373b905cf67dcbae96710cd3ad9c939c91b480ad
n20_G_tri.lrat
a6f617527bbffd7ae1b636313507972b31a3a80ee2fa1c4d2241c0c8dc39c15a

n22_G_graph.txt
efe67e0f7d7f15d12bbabb2571e01c243c4b3637c70784fc7e495f04328e21bc
n22_G_tri.cnf
7f2f69f57dcdbb71fcf65b25dc0ce328573a926aaeb13edff5b65febee5f0765
n22_G_tri.drat
8f01522b3400d6d5c45e190d70d57f6923a83f070e1d0c879151c39ef9304b69
n22_G_tri_opt.drat
18166372f15136ccf4a1b2b214dca8e22cb03486f3049c0f77246091b29d3b04
n22_G_tri.lrat
76888b0393960388a0efcf8f90eefba8640e209fabe71f99b5a8f2ec82af0d79

n24_G_graph.txt
29a805648abcbd9e037f9db28459759126ba60c4a8f33bd59d0bf8dec87f8881
n24_G_tri.cnf
37af375f5d10780f41e8f982308d5489aa867f786527a3ecfdee739971e8337f
n24_G_tri_opt.drat
ec8465bcaeab704429080b91eb8db64248daebb5dec2c7ebb5d07b1648877b01
n24_G_tri.lrat
ffefe38ca3487291b0cc52af4de2d9b06bfbd7d31c81c7b6ecd89ff4ca5ea165

lean_P14_P18_P20_P22_P24.zip contains the Lean 4 sources for these
five polygons, including the shared files imported by the 22-gon.
