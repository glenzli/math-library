# #h-f31d297ce978de2d 划分函数的纤维与 Płonka 分解

教材来源：Git 修订 `9f0c9e56408130fd65943089b0c48ad719e2cf41` 的 `books/universal-algebra/44_partition_functions_and_semilattice_decomposition.md`，第 7–72 行。设 $A$ 为非空集合，探针二元运算 $a\cdot b$ 满足 P1（幂等）、P2（结合）与 P3（尾部交换），即 $a\cdot a=a$、$(a\cdot b)\cdot c=a\cdot(b\cdot c)$、$a\cdot(b\cdot c)=a\cdot(c\cdot b)$。

命题 #h-e7784bfca50b1132（纤维关系与指标）：定义 $a\sim b$ 当且仅当 $a\cdot b=a$ 且 $b\cdot a=b$。仅由 P1–P3，该关系是等价关系，对探针运算为同余；实际商集 $I=A/{\sim}$ 是并半格，其中 $[a]\vee[b]=[a\cdot b]$。

证明：自反、对称直接成立；若 $a\sim b\sim c$，由结合性得到 $a\cdot c=(a\cdot b)\cdot c=a\cdot(b\cdot c)=a$，交换首尾得 $c\cdot a=c$。对 $a\sim a'$、$b\sim b'$，由 P2、P3 得 $(a\cdot b)\cdot(a'\cdot b')=(a\cdot a')\cdot(b\cdot b')=a\cdot b$，反向同理，故商上运算良定义。P3、P1 给 $(a\cdot b)\cdot(b\cdot a)=(a\cdot b)\cdot(a\cdot b)=a\cdot b$，反向同理，因此商上运算交换。商上运算继承结合、幂等，于是以 $i\le j$ 当且仅当 $i\vee j=j$ 定义偏序，所得二元并是最小上界。

再给任意无零元的有穷元签名。对每个 $r$ 元符号 $f$（$r\ge1$），额外要求 P4、P5：
$$
f(a_1,\ldots,a_r)\cdot b=f(a_1\cdot b,\ldots,a_r\cdot b),\qquad
b\cdot f(a_1,\ldots,a_r)=b\cdot a_1\cdots a_r.
$$

引理 #h-b7c3d9de4b61ce63（原运算的纤维指标）：每个纤维 $A_i=\{a\in A:[a]=i\}$ 对原签名运算封闭。更一般地，对任意 $a_k\in A_{i_k}$，有 $[f(a_1,\ldots,a_r)]=\bigvee_{k=1}^r i_k$，故纤维关系也是原代数同余。

证明：令 $u=f(a_1,\ldots,a_r)$，$c=a_1\cdots a_r$（非空积）。由 P5、P1，$u\cdot c=u\cdot u=u$、$c\cdot u=c\cdot c=c$，故 $[u]=[c]$。对正整数 $r$ 归纳，利用 @h-e7784bfca50b1132 给出的商上的二元并公式，$[c]$ 就是输入指标的非空有限并。若所有输入指标相同，则有限并仍为该指标，得到封闭性；对应输入分别同类时，有限并相同，得到原运算的同余条件。

定理 #h-97fb5a70989c586f（Płonka 分解）：对 $i\le j$，转运 $p_{ij}:A_i\to A_j$ 定义为 $p_{ij}(a)=a\cdot b$，其中 $b\in A_j$ 任取。其结果与代表无关，且 $p_{ii}=\mathrm{id}$、$p_{jk}\circ p_{ij}=p_{ik}$；所有转运都是原签名同态。在不交并 $\coprod_i A_i$ 上，原签名的每一运算由先把所有参数转运到 $j=\bigvee_k i_k$ 再在该纤维中计算得到。由自然双射 $(i,a)\mapsto a$，这个半格系统的 Płonka 和与原代数同构。

证明：由 @h-e7784bfca50b1132，指标等式确保 $a\cdot b\in A_j$。由 $b\sim b'$ 及 P3，$a\cdot b=a\cdot(b\cdot b')=a\cdot(b'\cdot b)=a\cdot b'$，故转运良定义。同层吸收给恒等；结合律以及 $b\cdot c$ 位于目标纤维给复合律。P4 给同态性。任意原运算结果 $u$ 按 @h-b7c3d9de4b61ce63 属于输入指标的共同并层，任选该层代表 $b$；于是 $u=u\cdot b=f(a_1\cdot b,\ldots,a_r\cdot b)$，是该层转运后原运算的值。所有纤维恰分割底集，故自然双射保持每一符号的运算，从而确为代数同构。
