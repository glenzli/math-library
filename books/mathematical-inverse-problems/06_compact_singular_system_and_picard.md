# 第六章　能把读数拟合好，不一定真有解

热扩散会把很细的温度变化磨平。若只准备恢复最平缓的几种变化，暂时忽略那些被磨得很弱的成分，通常还能算出一个合理的近似。但把保留的成分不断加多，哪怕每次都能更好地拟合读数，也不保证最后得到一份有限能量的初始温度。

第三章的矩阵只需要把有限个奇异坐标各除一次，这一步不会遇到级数发散。在无限维空间里，奇异值可以一个接一个地趋于零。下面先从一般的紧线性算子找出两套正交坐标，再确定哪些逐项可解的读数，确实能合成一个解。

## 6.1 由紧性得到奇异系统

设 $X,Y$ 为实 Hilbert 空间，$A:X\to Y$ 为紧线性算子，伴随记为 $A^*$。以下把 $\ker A$ 称为原空间的不可辨方向，把 $\ker A^*$ 称为读数空间的不可拟合方向。总有 $(\operatorname{ran}A)^\perp=\ker A^*$：一个 $y$ 与所有 $Ax$ 正交，恰好意味着 $\langle x,A^*y\rangle=0$ 对任意 $x$ 成立。取正交补可知 $\overline{\operatorname{ran}A}=(\ker A^*)^\perp$，但这个闭包不一定等于值域本身。

**定理 6.1（紧线性算子的奇异系统）。** 存在有限或可数的正数列 $(\sigma_j)$，在无限情形可按重数排成 $\sigma_1\ge\sigma_2\ge\cdots>0$ 且 $\sigma_j\to0$，以及正交归一组 $(v_j)\subset X$、$(u_j)\subset Y$，满足
$$
Av_j=\sigma_j u_j,\qquad A^*u_j=\sigma_j v_j.
$$
其中 $(v_j)$ 是 $(\ker A)^\perp$ 的正交归一基，$(u_j)$ 是 $\overline{\operatorname{ran}A}$ 的正交归一基，且
$$
Ax=\sum_j \sigma_j\langle x,v_j\rangle u_j\quad (x\in X). \tag{6.1}
$$
这里零算子对应空的奇异系统。级数在 $Y$ 中按范数收敛。

**证明。** $S=A^*A$ 是紧自伴算子，因为先应用紧算子 $A$，再应用有界算子 $A^*$；且 $\langle Sx,x\rangle=\|Ax\|^2\ge0$，故 $\ker S=\ker A$。由《泛函分析》定理 13.4 的紧自伴谱分解，其正特征值可记成 $\sigma_j^2$，相应正交归一特征向量 $(v_j)$ 的闭线性张成空间为 $(\ker A)^\perp$；无限情形特征值按重数趋于零。

令 $u_j=Av_j/\sigma_j$。由
$$
\langle u_i,u_j\rangle
=\frac{\langle v_i,Sv_j\rangle}{\sigma_i\sigma_j}
$$
可知这组向量正交归一；$A^*u_j=S v_j/\sigma_j=\sigma_jv_j$。各 $u_j$ 都在值域内。反过来，把任意 $x$ 正交拆成核分量与 $\sum_j\langle x,v_j\rangle v_j$，对部分和应用有界算子 $A$，取极限即得式（6.1）。因此 $\overline{\operatorname{ran}A}$ 就是这些 $u_j$ 的闭张成空间。

同一个算子不要求在原来给出的坐标里逐项相乘。这里的右奇异向量描述可辨的未知量方向，左奇异向量描述这些方向在读数里留下的形状；两组向量甚至生活在不同的空间里。

## 6.2 可解、近似可解与最小范数

把读数 $y\in Y$ 正交拆成
$$
y=y_\parallel+y_\perp,\qquad
y_\parallel=\sum_j c_j u_j,\quad c_j=\langle y,u_j\rangle,\quad
y_\perp\in\ker A^*.
$$

**定理 6.2（Picard 判据与最小二乘）。** 方程 $Ax=y$ 有解，当且仅当
$$
y_\perp=0,\qquad
\sum_j\frac{|c_j|^2}{\sigma_j^2}<\infty. \tag{6.2}
$$
在任何 $y$ 上，$\inf_{x\in X}\|Ax-y\|=\|y_\perp\|$；这个下确界能否达到，只由式（6.2）的级数条件决定。如果能达到，则唯一的最小范数最小二乘解为
$$
x^\dagger=\sum_j\frac{c_j}{\sigma_j}v_j,
$$
其他最小二乘解恰为 $x^\dagger+\ker A$。

**证明。** 若 $Ax=y$，由式（6.1）可知 $y_\perp=0$，且 $c_j=\sigma_j\langle x,v_j\rangle$。Bessel 不等式给出 $\sum_j |c_j/\sigma_j|^2\le\|x\|^2<\infty$。反之，如果这两个条件满足，则所写的 $x^\dagger$ 在 $X$ 中按范数收敛，由式（6.1）得到 $Ax^\dagger=y$。

对一般 $y$，有正交分解
$$
\|Ax-y\|^2=\|Ax-y_\parallel\|^2+\|y_\perp\|^2.
$$
取 $x_N=\sum_{j\le N}(c_j/\sigma_j)v_j$（有限情形保留所有存在的项即可），其像趋于 $y_\parallel$，故下确界恰为 $\|y_\perp\|$。若有最小二乘解，就必须满足 $Ax=y_\parallel$；由已经证明的可解判据，等价于级数条件。此时所有解只相差核元素，而 $x^\dagger$ 垂直于核，因此它是唯一最小范数解。

定义 $A^\dagger y=x^\dagger$，其中
$$
\operatorname{dom} A^\dagger=\operatorname{ran}A\oplus\ker A^*.
$$
这是 $Y$ 中的稠密线性子空间；这里的正交直和不保证闭。$A^\dagger$ 称为 Moore–Penrose 广义逆。它先把读数投到 $\overline{\operatorname{ran}A}$，然后只在该投影确有原像时返回唯一最小范数原像。

**命题 6.3（闭图不等于有界）。** $A^\dagger$ 的图在 $Y\times X$ 中闭。若 $A$ 有有限秩，则 $\operatorname{ran}A$ 闭且 $A^\dagger$ 在整个 $Y$ 上有界；若 $A$ 有无限秩，则 $\operatorname{ran}A$ 不闭且 $A^\dagger$ 在其定义域上无界。

**证明。** 设 $y_n\in\operatorname{dom} A^\dagger$、$y_n\to y$ 以及 $A^\dagger y_n\to x$。所有 $A^\dagger y_n$ 都在 $(\ker A)^\perp$，故 $x$ 也在其中。由 $A$ 与投影连续，$Ax=\lim_n A A^\dagger y_n=P_{\overline{\operatorname{ran}A}}y$。因此 $y$ 的可拟合投影确有原像，$y\in\operatorname{dom} A^\dagger$，且 $x=A^\dagger y$，即图闭。

有限秩时值域有限维而闭，式（6.2）里的和有限；若有正奇异值，$\|A^\dagger y\|\le(\min_j\sigma_j)^{-1}\|y\|$，零算子则给出零广义逆。无限秩时可以选互异指标 $j_k$ 使 $\sigma_{j_k}\le2^{-k}$。于是 $g=\sum_k\sigma_{j_k}u_{j_k}$ 在 $\overline{\operatorname{ran}A}$，但其 Picard 和为 $\sum_k1=\infty$，所以 $g\notin\operatorname{ran}A$，证明值域不闭。又因 $\|\sigma_j u_j\|=\sigma_j\to0$ 而 $A^\dagger(\sigma_j u_j)=v_j$ 的范数恒为 $1$，广义逆无界。

## 6.3 加上正则项以后

**命题 6.4（Hilbert 空间的 Tikhonov 公式）。** 对任意有界线性算子 $A:X\to Y$、$\alpha>0$ 和 $y\in Y$，泛函 $J_\alpha(x;y)=\|Ax-y\|^2+\alpha\|x\|^2$ 存在唯一最小点，且
$$
R_\alpha y=(A^*A+\alpha I)^{-1}A^*y,\qquad
\|R_\alpha\|\le\frac1{2\sqrt{\alpha}}. \tag{6.3}
$$

**证明。** 令 $T=A^*A+\alpha I$。由 $\langle Tx,x\rangle\ge\alpha\|x\|^2$ 和 Cauchy–Schwarz 不等式，$\|Tx\|\ge\alpha\|x\|$，所以 $T$ 单射且值域闭：像的收敛列对应原像的 Cauchy 列。又 $T=T^*$，故值域的正交补等于 $\ker T=\{0\}$。闭而稠密的值域就是 $X$，且逆有界。令 $z=T^{-1}A^*y$，对任意 $h\in X$ 展开平方，并用 $Tz=A^*y$ 消去一次项，得
$$
J_\alpha(z+h;y)-J_\alpha(z;y)=\|Ah\|^2+\alpha\|h\|^2.
$$
故 $z$ 为唯一最小点。把正规方程同 $z$ 作内积，得到 $\|Az\|^2+\alpha\|z\|^2=\langle y,Az\rangle\le\|y\|\|Az\|$。由 $(\|Az\|-\|y\|/2)^2\ge0$ 推得 $\alpha\|z\|^2\le\|y\|^2/4$，即所求噪声放大界。

**推论 6.5（读数收敛与解收敛不同）。** 若 $A$ 紧，用定理 6.1 的奇异系统可写
$$
R_\alpha y=\sum_j\frac{\sigma_j c_j}{\sigma_j^2+\alpha}v_j,\qquad
A R_\alpha y=\sum_j\frac{\sigma_j^2 c_j}{\sigma_j^2+\alpha}u_j. \tag{6.4}
$$
当 $\alpha\downarrow0$ 时，对每个 $y\in Y$，$A R_\alpha y\to y_\parallel$。若 $y\in\operatorname{dom}A^\dagger$，则 $R_\alpha y\to A^\dagger y$ 在 $X$ 中成立；若 $y\notin\operatorname{dom}A^\dagger$，则 $\|R_\alpha y\|\to\infty$。

**证明。** 在正规方程中对 $v_j$ 取坐标，并对 $\ker A$ 测试，得到第一式和零核分量，再应用 $A$ 得第二式。第二式中的乘子均不超过 $1$，逐项趋于 $1$，且 $\sum_j|c_j|^2<\infty$；先控制尾项再比较有限项，便得 $A R_\alpha y\to y_\parallel$。若 $y\in\operatorname{dom} A^\dagger$，把第一式写成对 $c_j/\sigma_j$ 乘同一个乘子，采用同一论证得 $X$ 中的收敛。否则平方范数为
$$
\sum_j\left(\frac{\sigma_j^2}{\sigma_j^2+\alpha}\right)^2\frac{|c_j|^2}{\sigma_j^2}.
$$
当 $\alpha\downarrow0$，任意固定有限部分趋于对应的 Picard 部分和，而后者可以任意大。故整个范数趋于无穷。

**例题 6.6（热扩散留下的读数）。** 在 $L^2(0,\pi)$ 上取正弦基 $e_j=\sqrt{2/\pi}\sin(jx)$。固定热时间 $T>0$，把热扩散算子定义为 $A e_j=e^{-Tj^2}e_j$。考虑读数 $y=\sum_{j\ge1}e^{-Tj^2}j^{-1/2}e_j$。它能被某个平方可积初始温度精确拟合吗？调整正则参数时会观察到什么？

**解。** $A$ 的有限阶截断是有限秩算子，算子范数误差为 $\sup_{j>N}e^{-Tj^2}\to0$，所以 $A$ 紧。它的奇异值为 $e^{-Tj^2}$，且无数据正交余项。$y$ 的系数平方和收敛，但 Picard 和为 $\sum_j1/j=\infty$，因此 $y$ 没有平方可积原像。减小 $\alpha$ 时，$AR_\alpha y$ 确实趋于 $y$，但 $\|R_\alpha y\|$ 趋于无穷。若只看拟合残差，这两种情形会被误认为同一个“收敛”。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　在 $\ell^2$ 上设 $A e_j=j^{-1}e_{j+1}$。对 $p>1/2$ 给出读数 $y=e_1+\sum_{j\ge1}j^{-p}e_{j+1}$。求右、左奇异向量和正交余项；判断何时有最小二乘解、求最小残差下界，并区分 $\alpha\downarrow0$ 时正则解的行为。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　取 $A=\begin{pmatrix}2&1\\4&2\end{pmatrix}$、$y=(3,4)^{\mathsf T}$。用奇异系统求最小残差、最小范数最小二乘解及 $R_\alpha y$，再直接用正规方程核对。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　设 $A$ 紧，记 $P=P_{(\ker A)^\perp}$。证明 $R_\alpha A\to P$ 强收敛；证明当 $A$ 有限秩时收敛还在算子范数下成立，并求出无限秩时 $\|R_\alpha A-P\|$ 的精确值。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　设 $A$ 紧。对稠密定义的 $B=A^\dagger:\operatorname{dom}A^\dagger\subset Y\to X$，约定 $x\in\operatorname{dom}B^*$ 当且仅当存在 $z\in Y$ 使 $\langle By,x\rangle_X=\langle y,z\rangle_Y$ 对所有 $y\in\operatorname{dom}B$ 成立，此时 $B^*x=z$。用奇异坐标证明 $(A^\dagger)^*=(A^*)^\dagger$，包括两边的定义域相同。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　在 $L^2(0,1)$ 上令 $(Af)(t)=\int_0^t f(s)\,ds$。证明 $A$ 紧，求伴随，并由 $A^*A$ 的本征方程确定全体正奇异值及相应的左右奇异向量。特别说明左右奇异向量为什么不是同一组。

</div>
