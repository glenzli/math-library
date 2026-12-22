# 第九章　按水平集切开积分：标量余面积公式

一张地形图上，等高线各有各的长度。如果把所有等高线的长度相加，能读出这片区域的面积吗？在斜坡较陡的地方，同样一段高度差只对应很窄的一条地带；坡缓时，地带更宽。所以水平集的内在面积只是账目的一部分，还需要知道函数值改变一单位时，横跨了多远。第八章解决了怎样量一张倾斜的图。本章把它用在水平集上，推导那个梯度权重，并检查梯度为零的地方为什么不能草率地把分母写成零。

## 9.1 用函数值换下一个坐标

设 $U\subseteq\mathbb R^d$ 开，$d\ge2$，$f:U\to\mathbb R$ 为 $C^1$。写 $\Sigma_t=f^{-1}(\{t\})$，称为水平 $t$ 的水平集。记
$$
R_f=\{x\in U:\nabla f(x)\ne0\},\qquad C_f=U\setminus R_f.
$$
这里 $R_f$ 记录的是非临界的**点**，不能和正则值混淆；同一个水平集可同时含有两类点。水平集上的面积统一使用第八章的归一化 $\mathscr H^{d-1}$，在平坦水平集上就是普通的 $(d-1)$ 维面积。

**引理 9.1（水平集的局部坐标）。** 在 $R_f$ 的任一点附近，可重排坐标为 $x=(x',x_d)$，其中 $x'\in\mathbb R^{d-1}$，使 $\partial_d f\ne0$。在适当邻域 $V$ 上，
$$
x\longmapsto (x',f(x))
$$
是到某个开集 $W\subseteq\mathbb R^{d-1}\times\mathbb R$ 的 $C^1$ 微分同胚，逆映射可写成 $\Psi(y,t)=(y,\phi(y,t))$。它满足
$$
|\det D\Psi(y,t)|=\frac1{|\partial_d f(\Psi(y,t))|},
\qquad
\sqrt{1+|\nabla_y\phi(y,t)|^2}
=\frac{|\nabla f(\Psi(y,t))|}{|\partial_d f(\Psi(y,t))|}.
\tag{9.1}
$$

**证明。** 原映射的雅可比矩阵由左上角单位矩阵、右上角零列及最后一行 $Df$ 组成，行列式为 $\partial_d f$，所以可用逆函数定理。逆映射的前 $d-1$ 坐标仍为 $y$。对 $f(y,\phi(y,t))=t$ 分别按 $t$ 与 $y$ 求导，
$$
\partial_t\phi=\frac{1}{\partial_d f(\Psi)},\qquad
\nabla_y\phi=-\frac{\nabla_{x'} f(\Psi)}{\partial_d f(\Psi)}.
$$
由 $D\Psi$ 的分块形式，第一项给出体积换元的倍率；第二项配上第八章的标量图面积项，即得（9.1）。

同一个局部坐标同时算出了两种倍率：把 $(y,t)$ 变回体积坐标时除以 $|\partial_d f|$；固定 $t$ 量图面积时，分子多出一个 $|\nabla f|$。二者相除，与选择哪一个坐标来置换无关。

## 9.2 在非临界部分，把图面积和体积对上

**命题 9.2（非临界部分的余面积公式）。** 设 $g:U\to[0,\infty]$ 是非负 Borel 函数，则
$$
\int_{R_f}g(x)|\nabla f(x)|\,d\mathcal L^d(x)
=\int_{\mathbb R}
\left(\int_{\Sigma_t\cap R_f}g(x)\,d\mathscr H^{d-1}(x)\right)dt .
\tag{9.2}
$$
右边内积分是 $t$ 的 Lebesgue 可测函数，允许两边为无穷。

**证明。** 先取引理 9.1 的一个坐标邻域 $V$，把 $g$ 限制在 $V$，做 Lebesgue 换元：
$$
\int_V g|\nabla f|\,d\mathcal L^d
=\int_W g(\Psi(y,t))
 \frac{|\nabla f(\Psi(y,t))|}{|\partial_d f(\Psi(y,t))|}\,dy\,dt .
$$
该非负 Borel 被积函数可在 $W$ 外补零，Tonelli 定理给出按 $t$ 先取水平截面的积分。对固定 $t$，令 $W_t=\{y:(y,t)\in W\}$，这是开集。图 $y\mapsto(y,\phi(y,t))$ 恰好参数化 $\Sigma_t\cap V$，且第八章的图面积倍率等于（9.1）的第二项。因此带权面积公式把内积分识别为 $\int_{\Sigma_t\cap V}g\,d\mathscr H^{d-1}$。这给出局部公式及其可测性。

由于 $R_f$ 是 $\mathbb R^d$ 的开子集，可用可数个这样的坐标邻域 $V_j$ 覆盖。令 $B_j=V_j\setminus\bigcup_{i<j}V_i$，在每个 $V_j$ 对 $g\,\mathbf1_{B_j}$ 使用局部公式。$B_j$ 两两不交，且覆盖 $R_f$；所以体积端按可列可加性相加，水平集端按每个 $t$ 上的测度可加性及单调收敛相加，就得到（9.2）。这样即使一个水平集需要很多局部图，也没有把交叠部分算多次。

## 9.3 水平集里遇到临界点怎么办？

在体积端，$|\nabla f|$ 在 $C_f$ 上为零。这还不能直接推出水平集端可以略去 $C_f$：某个特殊水平集的临界部分可能很大（例如 $f$ 在一片开区域上为常数）。所需的是对几乎每个高度，它在所用的 $(d-1)$ 维测度下为零；这并不是要求所有临界值组成零测集。

**引理 9.3（临界纤维几乎处处面积为零）。** 在上述 $C^1$ 条件下，对 Lebesgue 几乎每个 $t\in\mathbb R$，
$$
\mathscr H^{d-1}(C_f\cap\Sigma_t)=0 .
\tag{9.3}
$$

**证明。** 先固定紧集 $K\subseteq C_f$。用边长 $\delta$ 的闭格子覆盖空间，只考虑与 $K$ 相交的那些格子 $Q$。因为 $K$ 紧且包含于开集 $U$，在 $\delta$ 充分小时，所有这些格子都在 $U$ 内；因 $K$ 有界，数目至多为 $C_K\delta^{-d}$。在每个格子中固定一个 $K$ 点，梯度在它处为零；在 $K$ 的一个紧邻域内，梯度一致连续，因此有不依赖格子的 $\eta_\delta\to0$，使得 $\sup_Q|\nabla f|\le\eta_\delta$。利用格子是凸的，$f$ 在 $K\cap Q$ 上的振幅至多为 $\eta_\delta\sqrt d\,\delta$。令 $I_Q$ 为从该集合的最小函数值到最大函数值的闭区间，包括振幅为零时的单点。

对任意 $t$，格子中只有 $t\in I_Q$ 的那些格子才能接触 $K\cap\Sigma_t$。于是该水平截面的归一化尺度费用有上界
$$
\mathscr H_{\sqrt d\,\delta}^{d-1}(K\cap\Sigma_t)
\le M_\delta(t):=\frac{1}{c_{d-1}}
(\sqrt d\,\delta)^{d-1}\sum_{Q:Q\cap K\ne\varnothing}\mathbf 1_{I_Q}(t).
\tag{9.4}
$$
这里仍用（8.1）的常数，即尺度费用也除以 $c_{d-1}$。函数 $M_\delta$ 是非负可测的。使用区间长度界与格子数界，
$$
\int_{\mathbb R}M_\delta(t)\,dt
\le \frac{C_K}{c_{d-1}}\delta^{-d}
(\sqrt d\,\delta)^{d-1}\,(\eta_\delta\sqrt d\,\delta)
=\frac{C_K d^{d/2}}{c_{d-1}}\,\eta_\delta\ \longrightarrow\ 0 .
$$
取任意趋于零的格长序列 $\delta_i$。由尺度费用的定义，$\mathscr H^{d-1}(K\cap\Sigma_t)\le\liminf_i M_{\delta_i}(t)$。对右边用 Fatou 引理可知它几乎处处为零。这个步骤只对明确可测的上界函数用 Fatou，不需要预先证明 $K$ 的纤维面积随 $t$ 可测。最后 $C_f$ 在 $U$ 中相对闭，用紧子集可数耗尽它；将可数个零测例外高度合起来，再用 Hausdorff 测度次可加性，即得（9.3）。

**定理 9.4（$C^1$ 标量余面积公式）。** 对任意 $g:U\to[0,\infty]$ 非负 Borel，
$$
\int_U g(x)|\nabla f(x)|\,d\mathcal L^d(x)
=\int_{\mathbb R}\left(\int_{\Sigma_t}g(x)\,d\mathscr H^{d-1}(x)\right)dt .
\tag{9.5}
$$
乘积在 $\nabla f=0$ 处取零。右侧内积分作为 Lebesgue 可测函数积分，并不声称它在每一个高度都有限。

**证明。** 体积端可略去 $C_f$。水平集端由引理 9.3，对几乎每个 $t$，临界部分的 $\mathscr H^{d-1}$ 测度为零，在其上积分非负函数也为零，即使该函数在零测部分取无穷。故完整的内积分在一个 Lebesgue 零测集外等于（9.2）的内积分；Lebesgue 测度完备，因而它也可测。再用命题 9.2 即得公式。更一般的 Lipschitz 映射及高维目标情形可参见 [Federer《Geometric Measure Theory》](https://doi.org/10.1007/978-3-642-62010-2)；这里的证明只使用标量的 $C^1$ 局部坐标和临界集覆盖。

**例题 9.5（一个立体用平面切片量体积）。** 令 $U=\mathbb R^3$，$f(x,y,z)=z$，$g$ 是单位开球的指示函数。左侧是球的体积，因为 $|\nabla f|=1$。在 $|t|<1$，水平集交球是半径 $\sqrt{1-t^2}$ 的平面圆盘，其 $\mathscr H^2$ 面积为 $\pi(1-t^2)$；其余高度贡献为零。故右侧为 $\int_{-1}^1\pi(1-t^2)\,dt=4\pi/3$。这里能直接积分平面截面积，是因为用的高度函数本身就是单位速度的坐标。

## 9.4 推前密度为什么要反过来除以梯度？

**推论 9.6（非临界体积的推前密度）。** 对非负 Borel 权重 $a$，定义测度
$\mu=f_*(a\,\mathbf1_{R_f}\,\mathcal L^d)$，即 $\mu(B)=\int_{R_f\cap f^{-1}(B)} a\,d\mathcal L^d$。则对任意 Borel 集 $B\subseteq\mathbb R$，
$$
\mu(B)=\int_B \rho(t)\,dt,\qquad
\rho(t)=\int_{\Sigma_t\cap R_f}\frac{a(x)}{|\nabla f(x)|}\,d\mathscr H^{d-1}(x).
\tag{9.6}
$$

**证明。** 在（9.2）中取非临界部分的权重 $g(x)=a(x)\mathbf1_B(f(x))/|\nabla f(x)|$，其余地方取零。左侧梯度相消，正好是 $\mu(B)$；右侧指示函数在每个水平集上等于 $\mathbf1_B(t)$。这给出密度表示。若 $a$ 在 $C_f$ 上也承载体积，未限制在 $R_f$ 的推前还须另加这部分，不能用除法处理。例如一片有正体积的平坦区域可在同一高度形成点质量。

同一公式在两种任务里相反地使用梯度：体积乘梯度，才能按内在水平集面积求和；若只想把原体积按函数值压成一维测度，水平集上的密度就要除以梯度。梯度大的地方穿过同一高度带所需的距离较短，分到的体积因而较少。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1（斜线切单位正方形）。** 取 $f(x,y)=2x+y$，$E=[0,1]^2$。对所有 $t$ 求 $\Sigma_t\cap E$ 的 $\mathscr H^1$ 长度；再求均匀分布于 $E$ 的点在 $f$ 下的推前密度，分别核对面积和梯度加权积分。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2（曲线的弧长倍率恰好相消）。** 在 $E=[1,2]\times[0,1]$ 上取 $f(x,y)=xy$。用水平曲线 $y=t/x$ 的图面积公式，求该区域 Lebesgue 测度经 $f$ 推前的密度，并检查总质量恰为 $1$。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3（平坦区域只在一个高度留下点质量）。** 在 $U=(0,3)\times(0,1)$ 上令 $f(x,y)=0$ 当 $x\le1$，$f(x,y)=(x-1)^2$ 当 $x>1$。证明 $f\in C^1(U)$，求 $f_*(\mathcal L^2|_U)$ 的点质量和连续密度，并用（9.5）核对 $\int_U|\nabla f|$。同时说明 $\mathscr H^1(C_f\cap \Sigma_0)$ 为什么是无穷，却不影响高度积分。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4（球的半径平方怎样分布）。** 设 $\omega_d=\mathcal L^d(B(0,1))$，$f(x)=|x|^2$。先用（9.6）和伸缩律推出 $\mathscr H^{d-1}(S^{d-1})=d\omega_d$。随后求均匀分布于半径 $R>0$ 的 $d$ 维球中一点的 $|x|^2$ 密度。注意原点不贡献点质量。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5（同一个高度的两张图都要计入）。** 取 $0<a<b$，固定有正有限 $(d-1)$ 维 Lebesgue 测度的 Borel 集 $D\subseteq\mathbb R^{d-1}$。在 $D\times(-a,b)$ 上定义 $f(y,s)=s^2$，原测度的密度为 $1+\lambda s$，其中 $|\lambda|b<1$。分段写出该测度经 $f$ 的推前密度，说明在哪一段两张水平图的 $\lambda$ 项抵消，并用一维积分核对总质量。

</div>
