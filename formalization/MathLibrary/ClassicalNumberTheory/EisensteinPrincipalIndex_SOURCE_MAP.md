# Eisenstein 整数主理想的实际指数

- 原书 books/classical-number-theory/27_eisenstein_integer_euclidean_norm_and_prime_classes.md 74–82 引理27.4（原文含证明，无单列配答）。
- 固定 revision 83557766cc91383beb8d514e1de88083b5494b33；精确 source SHA 见 JSONL。
- 实际整数二次代数中的乘法矩阵(对每个坐标向量)与范数的等式，非零范数为正，乘法单射。实际主理想底层整数子模确为乘法像，通过 Mathlib Smith 行列式指数得实际商基数等于范数；不冒认后续素元分类。
- Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6。依赖 CNT82 精确源/olean，Mathlib NormDeterminant.lean 1305a251435c74f4c62d61d461ee17903e80852029a56df1fde57b79f3182523 (olean 0a2c642d85138c6b13b0f8c527335b5407333f6e0c70f8ce39fc1629d07a4bc6), CardQuotient.lean 79993198e810d5cab56597d8c5df62c1526a603c2789891c1c83f34908712ea4 (olean 7215e9a782e505c046f5bf6abe8d4c32e571badd825400cb5cf0ac06324c8c0c).
- 严格单目标、源索引及独立标准公理回放。
