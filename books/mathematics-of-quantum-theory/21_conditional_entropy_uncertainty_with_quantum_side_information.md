# 第二十一章　若另一个量子系统保存了关联，测量不确定性还剩下多少

第20章证明单一量子态在两组相互无偏基中测量，读数熵之和至少为 $\log d$，混态时下界还要加上自身的混合熵。如果测量系统其实是一个较大联合态的一部分，另一部分保存着与它的关联，那么边缘态看起来非常混合，测量结果的条件熵却可能很小。区分两种观察记录的关键不是对边缘态重新计算普通 Shannon 熵，而是先保留联合量子系统，再计算条件 von Neumann 熵。这个做法与上一章的不确定性证明可以使用同一条相对熵路线。

## 21.1 保留旁信息时的条件读数熵

设联合状态 $\rho_{AB}$ 在有限维空间 $A\otimes B$ 上，$A$ 的维数为 $d$，$B$ 是保留的参考系统。在 $A$ 上使用第20章的两组正交基 $X,Z$ 及两种去相干通道。为减轻记号，将作用在 $A$ 上的去相干与 $B$ 上恒等通道的张量积仍记为 $\mathcal X,\mathcal Z$。例如
$$
 \rho_{XB}=\mathcal X(\rho_{AB})=\sum_iX_i\otimes\sigma_i,\qquad
 \sigma_i=(\langle x_i|\otimes I_B)\rho_{AB}(|x_i\rangle\otimes I_B).
$$
这里 $\sigma_i$ 是未归一化的正半定算子，迹 $p_i$ 为对应测量概率，且 $\sum_i\sigma_i=\rho_B$。因此 $\rho_{XB}$ 是各读数标签不同、参考系统可能不同的块对角密度矩阵。若 $p_i>0$，令 $\tau_i=\sigma_i/p_i$，它是给定读数时 B 的条件态。

定义
$$
 H(X|B)=S(\rho_{XB})-S(\rho_B),\qquad
 S(A|B)=S(\rho_{AB})-S(\rho_B).
$$
按相同方式定义 $H(Z|B)$。注意两种读数条件熵分别取各自测量后与 $B$ 的联合态，不意味着能在同一单份 $A$ 上同时得到两组读数。

**命题 21.1（块对角熵与读数条件熵）。** 对任意这样的状态，
$$
 H(X|B)=H(X)+\sum_{i:p_i>0}p_i S(\tau_i)-S(\rho_B),
 \qquad
 0\le H(X|B)\le H(X).
 \tag{21.1}
$$

**证明。** 在读数标签为 $i$ 的块中，联合态非零特征值为 $p_i\tau_i$ 的非零特征值；把各块谱汇总并展开对数，得到 $S(\rho_{XB})=H(X)+\sum_i p_i S(\tau_i)$。零概率块贡献为零。上界可由相对熵非负性得出，因为
$$
 H(X)-H(X|B)=\sum_{i:p_i>0}p_i D(\tau_i\Vert\rho_B)\ge0.
$$
等式将 $\rho_B=\sum_i p_i\tau_i$ 代入相对熵定义得到，且各支撑关系因 $\rho_B\succeq p_i\tau_i$ 而满足。

下界需要一个算子对数的序性质：若 $0<U\preceq V$，则 $\log U\preceq\log V$。证明可直接使用第19章的积分表示 $\log U=\int_0^\infty[(1+t)^{-1}I-(U+tI)^{-1}]dt$；由正定逆算子的变分式知 $U+tI\preceq V+tI$ 导致 $(U+tI)^{-1}\succeq(V+tI)^{-1}$，积分后即得对数序。若先设 $\rho_{AB}$ 正定，则 $\rho_{XB}$ 与 $\rho_B$ 都正定，且每块 $\sigma_i\preceq\rho_B$，因此
$$
 \rho_{XB}\preceq I_A\otimes\rho_B
 \quad\Longrightarrow\quad
 \log\rho_{XB}\preceq I_A\otimes\log\rho_B.
$$
用正半定态 $\rho_{XB}$ 乘并取迹，得到 $S(\rho_{XB})\ge S(\rho_B)$；这里迹保序是因为任意两个正半定矩阵 $C,D$ 有 $\operatorname{tr}(CD)\ge0$，不要求它们交换。若原态奇异，可先用 $(1-\epsilon)\rho_{AB}+\epsilon I_{AB}/\dim(A\otimes B)$ 作正定近似，所有相关密度矩阵连续趋近原矩阵；有限维熵连续（特征值连续且 $-s\log s$ 在零处连续），故取极限得到一般下界。

相比之下，一般的量子条件熵 $S(A|B)$ 不一定非负。例如联合态纯却纠缠时，$S(AB)=0$ 且边缘熵为正，就会得到负值。测量后的 $H(X|B)$ 在 (21.1) 下仍非负，这两种条件熵的区别正出现在下面的不确定性界中。

## 21.2 含量子旁信息的不确定性界

仍用最大基重叠 $c=\max_{i,j}|\langle z_j|x_i\rangle|^2$。

**定理 21.2（条件熵的两基不确定性）。** 对任意有限维联合态 $\rho_{AB}$，有
$$
 H(X|B)+H(Z|B)\ge S(A|B)-\log c.
 \tag{21.2}
$$

**证明。** 首先设 $\rho_{AB}$ 正定。对分块去相干也有与引理20.1 同样的相对熵恒等式，
$$
 D(\rho_{AB}\Vert\mathcal X(\rho_{AB}))
 =S(\rho_{XB})-S(\rho_{AB})=H(X|B)-S(A|B).
$$
这是因为 $\log\mathcal X(\rho_{AB})$ 在 X 标签上块对角，乘原态取迹只看同一组对角块，故也等于乘去相干态取迹。对相对熵两参数同时施行 $\mathcal Z$，由定理19.3，
$$
 H(X|B)-S(A|B)
 \ge D(\rho_{ZB}\Vert\mathcal Z\mathcal X(\rho_{AB})).
 \tag{21.3}
$$
第二个态在 Z 基中块对角；第 $j$ 个未归一化块为 $\sum_i |\langle z_j|x_i\rangle|^2\sigma_i$。每个系数至多为 $c$，各 $\sigma_i$ 均为正半定且其和为 $\rho_B$，故
$$
 0<\mathcal Z\mathcal X(\rho_{AB})\preceq c I_A\otimes\rho_B .
$$
由命题21.1 证明中得到的对数序，
$$
 \log\mathcal Z\mathcal X(\rho_{AB})
 \preceq (\log c) I_{AB}+I_A\otimes\log\rho_B .
$$
注意右侧的正算子 $c I_A\otimes\rho_B$ 未必是归一化态；这里只使用对数保序，并没有对它直接调用两个概率态间的相对熵公式。用 $\rho_{ZB}$ 乘上述不等式取迹，得到
$$
 \begin{aligned}
 D(\rho_{ZB}\Vert\mathcal Z\mathcal X(\rho_{AB}))
 &\ge -S(\rho_{ZB})-\log c-\operatorname{tr}(\rho_B\log\rho_B)\\
 &=-H(Z|B)-\log c.
 \end{aligned}
$$
其中使用去相干只作用于 $A$、故 $\rho_{ZB}$ 的 $B$ 边缘仍为 $\rho_B$。代回 (21.3) 并整理，得到 (21.2)。一般奇异态用命题21.1 中的正定近似，直接令各项熵收敛；$c$ 与态无关，故不等式保留。

若 $\rho_{AB}=\rho_A\otimes\rho_B$，由张量积熵的可加性知 $H(X|B)=H(X)$、$H(Z|B)=H(Z)$、$S(A|B)=S(\rho_A)$，定理21.2 恢复第20章的结果。若两系统有纠缠，$S(A|B)$ 可以是负值，新的下界可能大幅降低；这正是保留量子关联的效应。

## 21.3 最大纠缠与纯经典记录的对比

**例 21.3（最大纠缠态）。** 取 $A,B$ 都为 $d$ 维，固定共同编号的标准基，令
$$
 |\Phi\rangle=\frac1{\sqrt d}\sum_{j=1}^d|j\rangle_A|j\rangle_B,
 \qquad\rho_{AB}=|\Phi\rangle\langle\Phi|.
$$
联合态纯，$S(AB)=0$，但 $B$ 边缘为 $I_B/d$，熵为 $\log d$。故 $S(A|B)=-\log d$。对 $A$ 的任意基 $\{|x_i\rangle\}$，有
$$
 (\langle x_i|\otimes I_B)|\Phi\rangle
 =\frac{1}{\sqrt d}|\bar x_i\rangle_B .
$$
共轭向量是关于固定标准基定义的，仍组成 B 的正交基。所以每个 $p_i=1/d$、给定读数的 B 态纯且彼此正交。由 (21.1) 得 $H(X|B)=\log d+0-\log d=0$。换任意 Z 基同理有 $H(Z|B)=0$。当两基相互无偏，$c=1/d$，(21.2) 的右端为 $-\log d+\log d=0$，此时等号成立。单独不看 B，则 A 边缘态为 $I_A/d$，两组读数各自均匀，普通熵和仍是 $2\log d$。

**例 21.4（只记录标准基标签的经典相关态）。** 改用混合态
$$
 \rho_{AB}=\frac1d\sum_{j=1}^d |j\rangle\langle j|_A\otimes|j\rangle\langle j|_B .
$$
联合态和 B 边缘的熵均为 $\log d$，所以 $S(A|B)=0$。若 X 为标准基，给定 X 标签后 B 是对应的纯态，仍有 $H(X|B)=0$。但若 Z 为与 X 相互无偏的基，则 Z 的每个标签都是均匀概率，且给定标签后 B 为 $I_B/d$，不再提供 Z 读数的信息。因此
$$
 H(Z|B)=\log d+\log d-\log d=\log d.
$$
这时 (21.2) 的两端都为 $\log d$。虽然两例的 A、B 边缘态完全相同，量子联合态和测量读数条件熵却不同。这个差别只能从联合态看出，不是由单系统的最大混合谱决定的。

## 21.4 习题

<div data-mb-exercise="ch21-ex01">

**21.1** 对乘积态 $\rho_A\otimes\rho_B$，严格核对条件读数熵退化为普通读数熵、量子条件熵退化为 $S(\rho_A)$，说明定理21.2 与上一章的关系。

</div>

<div data-mb-exercise="ch21-ex02">

**21.2** 在 $d=2$ 的最大纠缠态例中，X 取标准基、Z 取 Hadamard 基，列出 B 对应的四个归一化条件纯态，计算两个条件熵及界。

</div>

<div data-mb-exercise="ch21-ex03">

**21.3** 在二维经典相关混合态例中，写出对 A 作标准基、Hadamard 基测量时 B 的条件态，分别计算两个条件熵并核对取等情况。

</div>

<div data-mb-exercise="ch21-ex04">

**21.4** 设联合纯态 $|\psi\rangle=\sqrt p|00\rangle+\sqrt{1-p}|11\rangle$，$0<p<1$。X 是标准基，Z 是 Hadamard 基。计算 $H(X|B),H(Z|B),S(A|B)$，检查熵界。

</div>

<div data-mb-exercise="ch21-ex05">

**21.5** 若 B 仅保存经典标记 $b$，联合态为 $\rho_{AB}=\sum_b p_b \rho_A^b\otimes|b\rangle\langle b|$，证明 $H(X|B)=\sum_b p_bH(X;\rho_A^b)$、$S(A|B)=\sum_b p_b S(\rho_A^b)$；说明可以如何通过普通熵不确定性逐项平均证明 (21.2)。

</div>

[查看习题解答](SOLUTIONS.md#第二十一章)
