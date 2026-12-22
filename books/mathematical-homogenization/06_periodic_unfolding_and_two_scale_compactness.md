# 第六章　周期展开与双尺度紧性

把相间的冷热条纹画得越来越细，从远处看只剩下平均颜色；若每次都将镜头移到同样的胞内位置，条纹并没有消失。上一章通过特殊的试验场找回这部分信息。本章采用另一种做法：把每一个小胞中的函数搬到同样大小的参考胞上，再用原来的胞位置记下它来自哪里。这样得到的函数同时保留宏观位置和胞内位置。小胞刚好铺满整个区域时，搬运完全不改变积分，连平方范数都不变，弱紧性就可以直接在一个固定的希尔伯特空间里使用。

## 6.1 同一个点，用两种位置来读

取 $\Omega=(0,1)^d$、$Y=(0,1)^d$，分别用 $x$ 与 $y$ 作宏观、胞内变量。本章只用 $N\in\mathbb N$、$\varepsilon_N=1/N$。对多指标 $k\in\{0,\ldots,N-1\}^d$，记
$$
C_{N,k}=\frac{k+Y}{N},\qquad k_N(x)=\lfloor Nx\rfloor,\qquad
y_N(x)=Nx-k_N(x).
$$
取整逐坐标进行。小胞的面是零测集，不必给面上的值，所有函数恒等式均按几乎处处理解。

**定义 6.1（周期展开）。** 对 $v\in L^2(\Omega)$，定义
$$
(\mathcal U_N v)(x,y)=v\!\left(\frac{k_N(x)+y}{N}\right).
\tag{6.1}
$$
对于 $x\in C_{N,k}$，$\mathcal U_N v$ 固定在该胞中取值，但用 $y$ 遍历整个胞。式中没有将两个独立变量约成一条对角线：$x$ 负责选小胞，$y$ 才决定胞内位置。

**命题 6.2（等距与乘法）。** $\mathcal U_N$ 是 $L^2(\Omega)$ 到 $L^2(\Omega\times Y)$ 的线性等距嵌入；对 $L^1$ 函数同样保积分。若 $b\in L^\infty(Y)$ 周期延拓，且 $v\in L^2(\Omega)$，则
$$
\mathcal U_N[b(y_N(\,\cdot\,))v](x,y)=b(y)\mathcal U_Nv(x,y).
\tag{6.2}
$$
对向量值和矩阵值函数逐分量使用同样的定义；若 $v,w\in L^2(\Omega)$，还可在 $L^1$ 意义下写 $\mathcal U_N(vw)=(\mathcal U_Nv)(\mathcal U_Nw)$。

**证明。** 对 $a\in L^1(\Omega)$，先在 $x\in C_{N,k}$、$y\in Y$ 上分组积分。每格的展开积分为
$$
N^{-d}\int_Y a\!\left(\frac{k+y}{N}\right)\mathrm dy
=\int_{C_{N,k}}a(z)\,\mathrm dz.
$$
相加得到保积分。取 $a=|v|^2$ 得等距；缩放将零测集保持为零测集，从而算子不依赖于代表值。(6.2) 来自 $y_N((k+y)/N)=y$，而同一点代入两个函数就给出乘法公式。

**例 6.3（普通弱极限不保乘积）。** 在 $\Omega=(0,1)$ 上取 $v_N(x)=\sin(2\pi Nx)$。则 $\mathcal U_Nv_N(x,y)=\sin(2\pi y)$，平方范数恒为 $1/2$。在物理区间中，第五章的周期平均给 $v_N\rightharpoonup0$，但 $\int_0^1v_N^2=1/2$，不是两个弱极限相乘的积分。符号相反的 $\widetilde v_N=-v_N$ 有相同的普通弱极限，与 $v_N$ 的内积却是 $-1/2$。展开以后的胞内函数能够区分这两种相位。

## 6.2 展开能表示哪些函数

令 $E_N^x$ 表示只对宏观变量作小胞平均，即对 $x\in C_{N,k}$ 定义
$$
(E_N^x F)(x,y)=N^d\int_{C_{N,k}}F(z,y)\,\mathrm dz;
$$
若无胞内变量，就记作 $E_N v(x)$。 对单变量的宏观函数 $v(x)$，以下把它与 $Y$ 上常值的函数 $v(x,y)=v(x)$ 视为同一读数。

**命题 6.4（胞平均、像空间与折回）。** $E_N^x$ 是到“每个 $C_{N,k}$ 上对 $x$ 常值”的子空间的正交投影，在 $L^2(\Omega\times Y)$ 中满足 $E_N^x F\to F$。这个子空间恰是 $\mathcal U_N$ 的像。定义折回算子 $\mathcal R_N$：先取 $F$ 的小胞平均，在第 $k$ 格得到 $L^2(Y)$ 函数 $F_{N,k}(y)$，再在该格令
$$
(\mathcal R_NF)(x)=F_{N,k}(y_N(x)),\qquad x\in C_{N,k}.
$$
则 $\mathcal U_N\mathcal R_NF=E_N^xF$、$\mathcal R_N\mathcal U_Nv=v$。特别地，每个 $L^2(\Omega\times Y)$ 函数都可成为某列物理函数的强展开极限。

**证明。** Jensen 不等式给 $E_N^x$ 的范数至多 $1$。它对已经在每格宏观常值的函数不改动；在每格先积分 $F-E_N^x F$ 得零，故误差正交于该子空间。若 $F(x,y)=\varphi(x)b(y)$，$\varphi$ 在闭立方体连续，$b\in L^2(Y)$，则在格内 $\varphi$ 的最大变化随网格加密一致趋零，因此 $E_N^xF\to F$。这类有限和在乘积 $L^2$ 中稠密：可先用矩形指标的有限线性组合逼近，再用连续函数逼近每个宏观指标。结合投影的一致界，结论对所有 $F$ 成立。

对每个平均值函数 $F_{N,k}$ 选一个 $L^2(Y)$ 代表；改变它在零测集上的值，只在 $C_{N,k}$ 的零测集上改变折回值，因为 $y_N$ 在格内是仿射双射。这比直接给任意 $F$ 代入 $(x,y_N(x))$ 安全：后者把一个乘积空间的等价类限制到零测集，通常无定义。由 (6.1) 计算，折回再展开恰是平均；对已经是展开像的函数，折回再现原值。于是得到所述像空间与两个恒等式。给定 $F$，取 $v_N=\mathcal R_NF$ 就有 $\mathcal U_Nv_N=E_N^xF\to F$。

**命题 6.5（固定宏观函数和它的展开）。** 对每个固定 $v\in L^2(\Omega)$，$\mathcal U_N v\to v(x)$ 于 $L^2(\Omega\times Y)$。若 $v_N\to v$ 于物理空间的 $L^2(\Omega)$，也有 $\mathcal U_Nv_N\to v(x)$。

**证明。** 若 $v$ 在闭立方体上连续，因 $x$ 与 $(k_N(x)+y)/N$ 在同一格中，两点距离至多 $\sqrt d/N$，一致连续性给结论。连续函数的 $L^2$ 稠密性及展开等距给一般情形。第二式把差分成 $\mathcal U_N(v_N-v)$ 与 $\mathcal U_Nv-v(x)$，首项的范数等于物理空间原差的范数。

## 6.3 双尺度弱极限保留了什么

**定义 6.6（双尺度收敛）。** 在本书的整胞网格中，若 $\mathcal U_Nv_N\rightharpoonup V$ 于 $L^2(\Omega\times Y)$，称 $v_N$ 双尺度弱收敛到 $V(x,y)$；把这个弱收敛改成强收敛，就称双尺度强收敛。定义中的极限函数可以依赖两个变量，不能事先只用一个函数 $V(x)$ 替代。

**定理 6.7（双尺度弱紧性与测试判据）。** 任一在 $L^2(\Omega)$ 中一致有界的序列有双尺度弱收敛子列。对给定有界序列及 $V\in L^2(\Omega\times Y)$，双尺度弱收敛等价于对每个 $\varphi\in C_c^\infty(\Omega)$、每个光滑周期函数 $b$，
$$
\int_\Omega v_N(x)\varphi(x)b(y_N(x))\,\mathrm dx
\longrightarrow\int_{\Omega\times Y} V(x,y)\varphi(x)b(y)\,\mathrm dx\,\mathrm dy.
\tag{6.3}
$$
若双尺度弱收敛成立，则普通弱极限是 $\overline V(x)=\int_Y V(x,y)\,\mathrm dy$。式 (6.3) 的正向结论也适用于 $\varphi\in L^2(\Omega)$、$b\in L^\infty(Y)$。

**证明。** 展开保持范数，弱子列紧性由乘积希尔伯特空间中的有界性给出。左边可改写为 $\int_{\Omega\times Y}\mathcal U_Nv_N\,(\mathcal U_N\varphi)b(y)$。由命题 6.5，$\mathcal U_N\varphi$ 强收敛到 $\varphi(x)$；乘以有界的 $b(y)$ 后仍强，于是与一个一致有界的弱收敛列配对给出 (6.3)。反过来，在假定 (6.3) 时，用同一个强收敛估计把 $\mathcal U_N\varphi$ 换成 $\varphi$，于是得到对固定乘积测试 $\varphi(x)b(y)$ 的收敛。其有限线性组合稠密于乘积 $L^2$：宏观用紧支撑光滑函数，胞内用三角多项式；可先对矩形指标分别逼近。统一的 $L^2$ 界将收敛推广到一切测试函数。最后取 $b=1$，用 Fubini 及任意宏观 $L^2$ 测试得普通弱极限。

**推论 6.8（一个弱、一个强，才可直接配对）。** 若 $\mathcal U_Nv_N\rightharpoonup V$，且 $\mathcal U_Nw_N\to W$ 于乘积 $L^2$，则
$$
\int_\Omega v_N w_N\longrightarrow\int_{\Omega\times Y}VW.
$$

**证明。** 先由命题 6.2 把左边改写成两个展开的内积，再加减 $\int(\mathcal U_Nv_N) W$。其中一项用强收敛和一致范数界，另一项用弱收敛。若两因子都只有双尺度弱收敛，这个论证不能使用，练习 6.3 的更快振荡给出反例。

## 6.4 带周期权的能量

**定理 6.9（下半连续与等号）。** 设 $A(y)$ 为可测、有界、对称半正定的周期矩阵，$\mathcal U_N v_N\rightharpoonup V$ 于向量值乘积 $L^2$。则
$$
\liminf_N\int_\Omega v_N(x)\cdot A(y_N(x))v_N(x)\,\mathrm dx
\ge \int_{\Omega\times Y}V(x,y)\cdot A(y)V(x,y)\,\mathrm dx\,\mathrm dy.
\tag{6.4}
$$
若有一致下界 $A(y)\ge\lambda I$，$\lambda>0$，则左边的能量序列**收敛**到右边，当且仅当 $\mathcal U_Nv_N$ 强收敛到 $V$。

**证明。** 令 $Z_N=\mathcal U_Nv_N$。由 (6.2)，能量等于 $\int Z_N\cdot A(y)Z_N$。把它相对 $V$ 展开成
$$
\int V\cdot A V+2\int(Z_N-V)\cdot AV+\int(Z_N-V)\cdot A(Z_N-V).
$$
第二项趋零，因为 $AV\in L^2$；最后一项非负，得下半连续。有统一下界时，能量收敛迫使 $\lambda\|Z_N-V\|_2^2$ 趋零。反过来，强收敛及 $A$ 有界使展开中后两项都趋零。只知道一个下极限恰好相等，不能据此断言整列强收敛。

周期展开的方法可对照原论文 [Cioranescu、Damlamian 与 Griso, *Periodic unfolding and homogenization*](https://comptes-rendus.academie-sciences.fr/mathematique/articles/10.1016/S1631-073X%2802%2902429-9/)，通过振荡测试定义双尺度收敛可见 [Allaire, *Homogenization and Two-Scale Convergence*](https://epubs.siam.org/doi/10.1137/0523084)。在本章的整胞约定下，没有被边界切开的格；因此这里的精确积分恒等式不包含边界余项。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 在一维取 $v(x)=x$。计算 $\|\mathcal U_N v-v(x)\|_{L^2(\Omega\times Y)}^2$ 和 $\|E_Nv-v\|_{L^2(\Omega)}^2$，并用一个正交分解解释两者的差。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 令 $\Omega=Y=(0,1)$、$N\ge2$，取 $v_N(x)=\mathbf 1_{\{y_N(x)<x\}}$。求其展开函数，证明它强收敛到 $V(x,y)=\mathbf 1_{\{y<x\}}$ 并计算平方误差。推导普通弱极限，说明为什么没有到该弱极限的物理 $L^2$ 强收敛。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 在一维令 $s_N(x)=\cos(2\pi(N+1)x)$、$r_N(x)=\cos(2\pi N^2x)$。求两个展开函数，判断各自的强弱极限。计算 $v_N=s_N+r_N$ 的展开函数与其弱极限的平方范数差的极限；给出 $r_N$ 与自身都双尺度弱收敛却内积不保极限的具体读数。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 在一维给定目标 $F(x,y)=xy$。求使 $\|\mathcal U_Nv-F\|_2$ 最小的 $v\in L^2(0,1)$，计算最小平方误差，并求这列最优 $v$ 的普通弱极限。说明最小点为何唯一。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 在一维取权 $A(y)=2+\cos(2\pi y)$，令 $v_N(x)=\sin(2\pi Nx)+\sin(2\pi N^2 x)$。求 $v_N$ 的双尺度弱极限与 (6.4) 两方的具体数值。再举一个非负但没有一致正下界的周期权，使能量收敛达到 (6.4) 的下界，却不双尺度强收敛。

</div>
