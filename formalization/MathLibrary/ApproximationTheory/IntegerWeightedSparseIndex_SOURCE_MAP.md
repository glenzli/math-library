# Approximation theory — Ch.77 integer weighted sparse index and actual node layers

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete lines 7–15 only.

- 7–15 theorem h-86e8c14103b2c246: 真实正整数权重各向异性稀疏梯形规则、公共网格及唯一最小坐标层，任意正公因子预算取Nat整除的等价归一，真实最大公因子归一后权重正且互素。 明确iIndex/iRule/iGrid是已验真实正实权重规则的整数嵌入；实际Nat点积与原jCost精确一致，因此真实索引为全部满足整数加权预算的张量差值。借实际H_j覆盖和唯一性、真实张量网格包含点等价坐标逐项层号比较，证明真实网格是具有唯一加权最小层满足预算的节点集，并等于实际新节点张量并集。任意正公因子逐项约去令加权代价恰为g倍，Nat整除不等式精确处理余数；Matlib Finset.gcd真实定义与已有gcd_div_eq_one证明权重归一至gcd=1且每项正，实际索引、规则及网格均不变。仅覆盖L7–15，不扩展不可公度实权重或未验合并权重公式。
