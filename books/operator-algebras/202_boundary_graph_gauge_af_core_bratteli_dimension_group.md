# 第二百零二章　自由群边界图的规范 AF 核与显式维数群

自由群的边界交叉积本身简单纯无限且没有迹态，但它的圆周规范固定代数却由递增的有限矩阵块构成，因而具有完全不同的有限投影结构。对于不回溯字图，每个顶点的入度和出度相同，矩阵块阶数沿层级以同一指数增长；块之间的复制次数由全一矩阵减逆字母置换矩阵控制。本章写出这份具体的 Bratteli 归纳系统，并用连接矩阵可逆于有理数域这一特殊结构显式计算其维数群。最终结果既有独立整数坐标，也有由固定整数的幂作分母的共同方向，为下一章研究正锥、唯一迹和投影比较奠定基础。

## 202.1　规范固定代数的层级矩阵块

令 $G=F_r$（$r\ge2$），$d=2r$、$q=d-1$，$E$ 为第 196 章的不回溯字图。以 $C=J-P$ 表示其邻接矩阵，其中 $J$ 是 $d$ 阶全一矩阵，$P$ 交换每对互逆字母坐标。记边界交叉积为 $B$，而其圆周规范固定代数记为
$$
\mathcal F=B^\gamma=\{x\in B:\gamma_z(x)=x,\ z\in\mathbb T\}.
$$

对 $n\ge0$、顶点 $s$，记 $\mathcal P_n(s)$ 是所有长 $n$、终点为 $s$ 的图路径集合，包含 $n=0$ 时的顶点路径。等长同终点路径的算子乘积 $S_\mu S_\nu^*$ 为矩阵单位。

**命题 202.1（每层矩阵块）。** 第 $n$ 层有限维子代数
$$
\mathcal F_n=
\operatorname{span}\{S_\mu S_\nu^*:|\mu|=|\nu|=n,\ r(\mu)=r(\nu)\}
$$
满足
$$
\mathcal F_n\cong \bigoplus_{s\in\mathcal D} M_{q^n}(\mathbb C),
\qquad
\mathcal F=\overline{\bigcup_{n\ge0}\mathcal F_n}.
\tag{202.1}
$$
各层共同含有 $B$ 的单位。

**证明。** 第 29 章命题 29.1 已证明，每个终点的路径矩阵单位给一个 $M_{|\mathcal P_n(s)|}$ 块，且这些有限维代数递增、其并稠密于规范固定代数。现在由每个顶点的入度恰为 $q$，$|\mathcal P_0(s)|=1$，且 $|\mathcal P_{n+1}(s)|=\sum_{t:C_{ts}=1}|\mathcal P_n(t)|$。归纳得所有终点的计数均为 $q^n$。每层单位为所有长度 $n$ 的路径值域投影之和；逐步用顶点 Cuntz–Krieger 关系扩展一条边，得到长度零层单位与所有后续层单位一致。证毕。

因此 $\mathcal F$ 是 AF（approximately finite-dimensional）代数，即递增有限维 $C^*$ 子代数并的范数闭包。即使 $\mathcal F$ 有忠实迹，也不与整个交叉积 $B$ 的纯无限性矛盾；两代数的投影等价允许的环境不同。

## 202.2　连接矩阵与 K 群归纳系统

**命题 202.2（块复制的连接矩阵）。** 由第 $n$ 层到第 $n+1$ 层的含幺嵌入，在终点为 $t$ 的新块中，将每个旧终点 $s$ 的矩阵块复制 $C_{st}$ 次。因此用各块秩一投影的类作为 $K_0(\mathcal F_n)\cong\mathbb Z^d$ 的坐标时，连接映射为
$$
z\longmapsto C^{\mathsf T}z=Cz .
\tag{202.2}
$$
第 $n$ 层单位元对应 $q^n\mathbf1$，其中 $\mathbf1=(1,\ldots,1)^{\mathsf T}$。

**证明。** 路径矩阵单位满足
$$
S_\mu S_\nu^*=\sum_{s(e)=r(\mu)}S_{\mu e}S_{\nu e}^*.
$$
因此每条从旧终点 $s$ 到新终点 $t$ 的边，对应在终点 $t$ 的新块里一个由末边区分的角内复制旧块，且不同边的角正交。故一个旧块的秩一投影送到在新块 $t$ 中的秩为 $C_{st}$ 的投影；按列向量记录各旧秩，新的第 $t$ 个坐标即 $\sum_s C_{st} z_s$。这给转置矩阵。因 $C=J-P$ 对称，转置等于自身。第 $n$ 层每个块的单位秩为 $q^n$，故总单位向量如述；也可用 $C\mathbf1=q\mathbf1$ 确认相容性。证毕。

由第 93 章引理 93.1–93.2，含共同单位的递增有限阶段的投影和稳定酉路径类都可在有限阶段见证，从而其 $K_0,K_1$ 是有限阶段对应群的归纳极限。对每个有限矩阵直和，$K_0$ 为按投影秩记录的 $\mathbb Z^d$，正锥（投影类）为 $\mathbb N_0^d$，$K_1=0$（有限维矩阵酉群路径连通，稳定后仍如此）。所以
$$
K_0(\mathcal F)\cong
\varinjlim(\mathbb Z^d,C),\qquad
K_1(\mathcal F)=0.
\tag{202.3}
$$
此归纳极限是关于所有阶段秩类的群归纳极限，并非前一章对整个图代数计算的 $\operatorname{coker}(I-C)$。两者的形成方式与所记录的等价关系不同。

## 202.3　整数矩阵的有理逆与共同方向

**引理 202.3（不回溯矩阵的有理逆）。** 矩阵 $C=J-P$ 在 $\mathbb Q^d$ 上可逆，并满足
$$
C^{-1}=-P+\frac{J}{q}.
\tag{202.4}
$$

**证明。** 因 $P^2=I$、$PJ=JP=J$、$J^2=dJ$，
$$
(J-P)(-P+J/q)
=-J+I+(d-1)J/q=I
$$
（使用 $q=d-1$）。因此右侧是 $C$ 的逆。证毕。

由此可将归纳极限具体放入有理格中。

**命题 202.4（维数群的有理实现）。** 在 $\mathbb Q^d$ 内定义
$$
\Gamma=\bigcup_{n\ge0}C^{-n}\mathbb Z^d.
$$
则 (202.3) 中的 $K_0(\mathcal F)$ 可等同于 $\Gamma$，而第 $n$ 层秩向量 $z$ 送到 $C^{-n}z$。单位元类对应 $\mathbf1$。

**证明。** 各阶段的映射 $z\mapsto C^{-n}z$ 由 $C^{-n-1}(Cz)=C^{-n}z$ 相容。集合 $C^{-n}\mathbb Z^d$ 递增，因为 $Cz\in\mathbb Z^d$；其并为群。归纳极限映射到此并满射。若阶段 $n$ 的 $z$ 与阶段 $m\ge n$ 的 $w$ 具有同一有理坐标，则 $C^{-n}z=C^{-m}w$，从而乘 $C^m$ 得 $C^{m-n}z=w$，恰表示在共同阶段已经相等。因此归纳极限映射单射。又第 $n$ 层单位向量是 $q^n\mathbf1$，且 $C\mathbf1=q\mathbf1$，所以其有理坐标恰为 $\mathbf1$。证毕。

## 202.4　维数群的显式整数和有理分母分解

记 $\mathbb Z[1/q]=\{k/q^n:k\in\mathbb Z,n\ge0\}$。

**定理 202.5（不回溯图 AF 核的显式 K 群）。** 有
$$
\Gamma=\mathbb Z^d+\mathbb Z[1/q]\mathbf1\subset\mathbb Q^d,
$$
并且作为带单位标记的阿贝尔群，
$$
(K_0(\mathcal F),[1_{\mathcal F}])
\cong(\mathbb Z^{d-1}\oplus\mathbb Z[1/q],(0,1)),\qquad K_1(\mathcal F)=0.
\tag{202.5}
$$

**证明。** 因 $\mathbb Z^d$ 为第零层嵌入，已包含于 $\Gamma$；又 $C^{-n}\mathbf1=q^{-n}\mathbf1$，所以 $\Gamma$ 包含任意 $\mathbb Z[1/q]\mathbf1$ 及两者之和。反向记 $\Lambda=\mathbb Z^d+\mathbb Z[1/q]\mathbf1$。由 (202.4)，对整数向量 $z$ 有
$$
C^{-1}z=-Pz+\frac{\sum_i z_i}{q}\,\mathbf1\in\Lambda .
$$
又对 $a\in\mathbb Z[1/q]$，$C^{-1}(a\mathbf1)=a\mathbf1/q\in\Lambda$。所以 $C^{-1}\Lambda\subseteq\Lambda$，从 $\mathbb Z^d\subseteq\Lambda$ 归纳得每个 $C^{-n}\mathbb Z^d$ 均包含于 $\Lambda$。故 $\Gamma=\Lambda$。

为给直和分解，选前 $d-1$ 个标准基向量 $e_1,\ldots,e_{d-1}$，与 $\mathbf1$ 一起组成 $\mathbb Z^d$ 的整数基：最后一个标准基向量 $e_d$ 可写成 $\mathbf1-\sum_{i<d}e_i$，且这些新向量线性独立。因此 $\Gamma$ 中每个元素唯一写为 $\sum_{i<d}k_i e_i+a\mathbf1$，其中 $k_i\in\mathbb Z$、$a\in\mathbb Z[1/q]$。这就是所述直和作为群的分解；单位对应 $\mathbf1$，所以标记为 $(0,1)$。第一 K 群已由 (202.3) 得零。证毕。

尽管这个直和分解把整数方向与有理分母方向分开，维数群的正锥并不是两个因子各自非负的乘积锥；下一章将直接从连接矩阵的长期正性找出真正的序结构。

## 习题

[查看本章题解](SOLUTIONS.md#第二百零二章)

<div data-mb-exercise="ch202-ex01">

**练习 202.1（AF 层级大小）。** 对 $F_2$ 的不回溯图，求 $\mathcal F_0,\mathcal F_1,\mathcal F_2,\mathcal F_3$ 的有限矩阵直和形式，并计算 $\mathcal F_2$ 的复向量空间维数。

</div>

<div data-mb-exercise="ch202-ex02">

**练习 202.2（旧秩向量的复制）。** 在 $F_2$，编号为 $(a,a^{-1},b,b^{-1})$。取阶段 $n$ 的秩向量 $z=(1,0,2,0)^{\mathsf T}$（假定 $n$ 足够大以容纳这些秩），计算下一阶段的秩向量 $Cz$。

</div>

<div data-mb-exercise="ch202-ex03">

**练习 202.3（有理逆具体计算）。** 在 $F_2$ 的四阶连接矩阵中，计算 $C^{-1} e_a$ 和 $C^{-1}\mathbf1$，并直接核对乘以 $C$ 后恢复原向量。

</div>

<div data-mb-exercise="ch202-ex04">

**练习 202.4（层级单位相容）。** 对 $F_3$，在阶段 $n=2$ 的单位秩向量是什么？将其经 $C^{-2}$ 识别到 $\Gamma$，再写成 (202.5) 的单位标记。

</div>

<div data-mb-exercise="ch202-ex05">

**练习 202.5（维数群直和坐标）。** 在 $F_2$ 的 $\Gamma=\mathbb Z^4+\mathbb Z[1/3]\mathbf1$ 中取 $y=(2,-1,0,3)^{\mathsf T}+\frac19\mathbf1$。使用 $(e_1,e_2,e_3,\mathbf1)$ 为基的形式写出其 $\mathbb Z^3\oplus\mathbb Z[1/3]$ 坐标。

</div>
