# 模七有限域的实际评价核

- 原书 books/classical-number-theory/27_eisenstein_integer_euclidean_norm_and_prime_classes.md 125–129 ch27-ex04；原配答 SOLUTIONS.md 1506–1510。
- 固定 revision 83557766cc91383beb8d514e1de88083b5494b33；精确 SHA 见 JSONL。
- 真实ZMod7两根2,4；实际整数二次代数评价，ω−2 分别值0,2。两个核恰为3+2ω和其共轭的主理想（直接坐标整除），均由范数7的实际素元生成，二者共轭积7且互不相伴。未调用一般UFD/三种分类证明，也不冒认此二者。
- Lean4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6。依赖 EisensteinPrimeSeven.lean SHA dbd4f952b443c3f11970ec1be3017542679812eab42acc6ac110e19f5c81f027 / olean 5fb4ac779625eaf901b7f7fc3c076e4274b1a73e66f345f342d8cc4985071c3c。
- 严格独立目标、原源配答索引及标准公理回放。
