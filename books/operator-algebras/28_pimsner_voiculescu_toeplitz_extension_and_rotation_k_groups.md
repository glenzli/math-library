# 第二十八章　交叉积的 Toeplitz 扩张与旋转代数的 K 群

单边位移的缺陷在基本 Toeplitz 扩张中只是一份紧投影。若每向前移动一格，还要用自同构改变系数，缺陷仍是紧的，但它进入较大代数时会拿「原来的系数」与「移动前的系数」相减。这一章先在矩阵单元上证明扩张，再从这个差读出 Pimsner–Voiculescu 列，并算出旋转代数的两个 K 群。

## 28.1　带系数的单边位移

设 $A$ 是含幺可分 $C^*$ 代数，$\alpha$ 为星自同构，$B=A\rtimes_\alpha\mathbb Z$，采用第二十五章的约定 $UaU^*=\alpha(a)$。在最小张量积 $B\otimes\mathcal T$ 中令
$$
\mathcal T_\alpha=C^*(\{a\otimes1:a\in A\}\cup\{v\}),\qquad v=U\otimes S .
$$
用 $P=1-vv^*=1\otimes P_0$ 记单边缺陷，写 $j(a)=a\otimes1$。

**命题 28.1（自同构的 Toeplitz 扩张）。** 有短正合列
$$
0\longrightarrow A\otimes\mathcal K
\xrightarrow{\Theta}\mathcal T_\alpha
\xrightarrow{q}B\longrightarrow0,
\qquad
\Theta(a\otimes E_{ij})=U^i a U^{-j}\otimes E_{ij},
$$
其中 $E_{ij}=S^iP_0(S^*)^j$，而 $q(j(a))=a$、$q(v)=U$。

**证明。** 因 $v^i j(a)P(v^*)^j$ 等于所写矩阵元，像在 $\mathcal T_\alpha$ 内。矩阵乘法使两个项相乘仅在中间指标相同时非零；此时相邻的两个 $U$ 幂抵消，系数正好相乘；取伴随则交换 $i,j$ 并取 $a^*$。在有限矩阵角里，这个映射就是由对角矩阵 $\operatorname{diag}(1,U,\ldots,U^{n-1})$ 共轭，将 $M_n(A)$ 等距送到 $M_n(B)$。这些映射相容，延拓为等距星同态 $\Theta$。左乘 $j(b)$ 只把系数 $a$ 换成 $\alpha^{-i}(b)a$，右乘则换成 $a\alpha^{-j}(b)$；乘 $v,v^*$ 只移动矩阵指标，越过零端时结果为零。因此像是闭双边理想，包含 $P$。

将 Toeplitz 第二因子取圆周符号，再在圆周的 $1$ 点取值，得到 $q$，它对生成元具有声称的值且杀掉 $\Theta$ 的像。反过来，在 $\mathcal T_\alpha/\operatorname{im}\Theta$ 中，$v$ 成为酉；它对 $j(A)$ 实行 $\alpha$，因为压缩前有 $v j(a)v^*=j(\alpha(a))(1-P)$。由整数交叉积的普适性得到从 $B$ 到此商的满星同态。复合到 $B$ 后在生成元上是恒等，反向复合在商的生成元上也是恒等，故正好得到所写的核。不需要假定张量后任意扩张仍正合。$\square$

## 28.2　第一条比较映射是 $1-\alpha_*^{-1}$

**外部输入（Pimsner–Voiculescu 的 Toeplitz K 等价）。** 在上述构造中，$j:A\hookrightarrow\mathcal T_\alpha$ 在 $K_0,K_1$ 上都是同构。这里只外引这一等价；它不是由上一节的短正合列自动推出。见 [Pimsner–Voiculescu 原论文](https://jot.theta.ro/jot/archive/1980-004-001/1980-004-001-005.html)，以及 [Gardella, Crossed Products and C*-Dynamics, Pimsner–Voiculescu 一节](https://www.math.chalmers.se/~gardella/Docs/DynamicsCourse/C-dynamics.pdf#page=89)。

**命题 28.2（比较映射）。** 由角嵌入 $a\mapsto a\otimes E_{00}$ 识别 $K_i(A\otimes\mathcal K)$，由 $j_*$ 识别 $K_i(\mathcal T_\alpha)$，则理想包含诱导 $1-\alpha_*^{-1}$。特别地，六项列有如下周期排列：
$$
\begin{aligned}
K_0(A)&\xrightarrow{1-\alpha_*^{-1}}K_0(A)\longrightarrow K_0(B)
\xrightarrow{\partial_0}K_1(A)\\
&\xrightarrow{1-\alpha_*^{-1}}K_1(A)\longrightarrow K_1(B)
\xrightarrow{\partial_1}K_0(A).
\end{aligned}
$$

**证明。** 以下省略矩阵稳定化的单位下标。对投影 $p\in M_n(A)$，有正交分解
$$
j(p)=\Theta(p\otimes E_{00})+v j(\alpha^{-1}(p))v^*.
$$
后一项与 $j(\alpha^{-1}(p))$ 由部分等距 $v j(\alpha^{-1}(p))$ 等价，故取 $K_0$ 类即得差。

若 $w\in U_n(A)$，角嵌入诱导的 $K_1$ 类在大代数中由 $\Theta(w\otimes E_{00})+1-P$ 表示。两个互补角上的酉给乘积分解
$$
j(w)=\bigl(\Theta(w\otimes E_{00})+1-P\bigr)
\bigl(vj(\alpha^{-1}(w))v^*+P\bigr).
$$
后一因子在 $K_1$ 中等于 $j(\alpha^{-1}(w))$：用上一章的块酉 $W_v$ 共轭 $\operatorname{diag}(j(\alpha^{-1}(w)),1)$，得到 $\operatorname{diag}(vj(\alpha^{-1}(w))v^*+P,1)$。于是取乘积的 $K_1$ 类也是相加并取差。将这两条计算放入上一章的六项正合列，并使用外引的 $j_*$ 同构，即得结果。$\square$

有的写法采用 $1-\alpha_*$，这可由改变实现酉的方向或重标其中的 K 群得到；在这里的具体角表示与 $UaU^*=\alpha(a)$ 约定下，计算确实给 $1-\alpha_*^{-1}$。

## 28.3　旋转代数保留两条整方向

对 $A=C(\mathbb T)$ 及圆周旋转自同构 $\alpha$，由旋转角从零变化到目标角给出到恒等的同伦，故 $1-\alpha_*^{-1}=0$。上一章已经得到 $K_0(A)=\mathbb Z\cdot[1]$、$K_1(A)=\mathbb Z\cdot[z]$。于是对第二十六章的旋转代数 $A_\theta$，有
$$
0\to\mathbb Z\to K_i(A_\theta)\to\mathbb Z\to0,\qquad i=0,1.
$$
右端为自由阿贝尔群，取其生成元的任一提升便分裂，故两个 K 群均同构于 $\mathbb Z^2$。在 $K_1$，一个生成元由底代数的坐标酉给出，另一个可取实现旋转的 $[U]$：因为等距提升 $v$ 的初始缺陷为零，值域缺陷是 $\Theta(1\otimes E_{00})$，所以 $\partial_1[U]=-[1_A]$。在 $K_0$，单位类是来自底代数的一条方向；这里只得到另一条的存在性，没有构造一个具体投影，也未计算唯一迹在它上面的值。计算对有理和无理旋转都成立，却并不否认第二十六章所区分的理想及迹结构。

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 对 $i,j\ge0$，分别计算 $v\Theta(a\otimes E_{ij})$、$\Theta(a\otimes E_{ij})v^*$、$\Theta(a\otimes E_{ij})v$。最后一项的 $j=0$ 要单独处理。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 令 $A=\mathbb C^4$，$\alpha$ 循环置换四个坐标。计算 $B=A\rtimes_\alpha\mathbb Z$ 的两个 K 群，并指出单位类与 $\partial_1[U]$ 在适当生成元下各是多少。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 对 $A=C(\mathbb T)$，把旋转改为 $\alpha(f)(z)=f(\bar z)$。求两个 K 群，指出底代数坐标酉及交叉积实现酉各生成哪条方向。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 对任意含幺可分 $A$ 和 $\alpha=\mathrm{id}$，从六项列得到 $K_i(A\rtimes_{\mathrm{id}}\mathbb Z)\cong K_i(A)\oplus K_{1-i}(A)$。这里 $K_{1-i}(A)$ 不一定自由，不能用自由群分裂；用令 $U$ 取 $1$ 的映射证明分裂。

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 令 $A=C(\mathbb T)\oplus C(\mathbb T)$，$\alpha(f,g)=(g,f\circ c)$，其中 $c(z)=\bar z$。写出 $1-\alpha_*^{-1}$ 在两种 K 群上的整数矩阵，计算交叉积的两个 K 群及 $K_0$ 中单位类的倍数。

</div>
