# 第四十六章　Perelman 的 F 泛函、第一变分与共轭热方程

本章引入 Perelman 的加权曲率泛函，推导度量与势函数联合变化下的第一变分。将 Ricci 流与相应共轭热方程结合，可借助微分同胚使加权测度固定，从而建立非负平方形式的单调公式及其谱量推论。

## 46.1　度量、势函数与测度的变分公式

设 $M^n$ 是连通闭（紧且无边界）光滑黎曼流形，$n\ge1$，取光滑正定度量 $g$ 和光滑实函数 $f$，定义

$$
 dm=e^{-f}dV_g,\qquad
 \mathcal F(g,f)=\int_M(R+|\nabla f|^2)\,dm .
 \tag{46.1}
$$

通常施加质量归一条件 $\int dm=1$，但第一变分公式并不以此归一化为前提。采用 $\Delta=\operatorname{div}\nabla$ 的符号，记 $R=\operatorname{tr}_g\operatorname{Ric}$。对于任意光滑一参数变化，记

$$
 h=\partial_sg,\qquad \phi=\partial_s f
$$

表示给定时刻的度量和函数导数，所有迹、范数及缩并在该时刻的 $g$ 下取。由行列式求导，

$$
 \partial_s dm=\left(\tfrac12\operatorname{tr}h-\phi\right)dm.
 \tag{46.2}
$$

逆矩阵的导数为 $-g^{-1}hg^{-1}$，因此

$$
 \partial_s|\nabla f|^2=-h(\nabla f,\nabla f)+2\langle\nabla f,\nabla\phi\rangle .
 \tag{46.3}
$$

标量曲率导数则为

$$
 \partial_s R=-\langle h,\operatorname{Ric}\rangle
                 +\nabla^j\nabla^i h_{ij}-\Delta\operatorname{tr}h .
 \tag{46.4}
$$

为推导该式，记联络的变分为张量 $C^k{}_{ij}=\partial_s\Gamma^k_{ij}$。由无挠性知 $C$ 在下标 $i,j$ 间对称。对 $\nabla g=0$ 作变分，得 $\nabla_i h_{jk}=g_{\ell k}C^\ell{}_{ij}+g_{j\ell}C^\ell{}_{ik}$；将三个循环指标的式子两加一减，利用对称性求解，即得

$$
 C^k{}_{ij}=\frac12g^{k\ell}
   (\nabla_i h_{j\ell}+\nabla_j h_{i\ell}-\nabla_\ell h_{ij}).
$$

曲率算子的变分为 $\partial_sR(X,Y)Z=(\nabla_X C)(Y,Z)-(\nabla_Y C)(X,Z)$，由曲率定义对参数求导及无挠性合并即可验证。Ricci 张量是曲率算子关于首、末指标的迹，因而
$\partial_s\operatorname{Ric}_{ij}=\nabla_k C^k{}_{ij}-\nabla_j C^k{}_{ik}$。缩并时
$g^{ij}C^k{}_{ij}=\nabla_i h^{ik}-\frac12\nabla^k\operatorname{tr}h$，且 $C^k{}_{ik}=\frac12\nabla_i\operatorname{tr}h$。再将逆度量的变分计入 $R=g^{ij}\operatorname{Ric}_{ij}$，即得 (46.4)。

## 46.2　加权曲率泛函的第一变分

记 $A=\operatorname{Ric}+\nabla^2 f$，其中 $\nabla^2 f$ 是 Hessian。

**定理 46.1（加权曲率能量的第一变分）。** 对任意上述光滑变化，

$$
 \boxed{
 \partial_s\mathcal F
 =\int_M\left[-\langle h,A\rangle+
          (R+2\Delta f-|\nabla f|^2)
               \left(\tfrac12\operatorname{tr}h-\phi\right)\right]dm .}
 \tag{46.5}
$$

**证明。** 将 (46.2)–(46.4) 代入 (46.1) 的导数，分别计算被积函数及密度的变分项。由紧性及光滑性可在积分号下求导。在闭流形上作分部积分，并利用

$$
 \nabla^2(e^{-f})=e^{-f}(df\otimes df-\nabla^2 f),\qquad
 \Delta(e^{-f})=e^{-f}(|\nabla f|^2-\Delta f),
$$

可得

$$
 \begin{aligned}
 \int_M\nabla^j\nabla^ih_{ij}\,dm
 &=\int_M\bigl(h(\nabla f,\nabla f)-\langle h,\nabla^2f\rangle\bigr)dm,\\
 -\int_M\Delta\operatorname{tr}h\,dm
 &=\int_M\operatorname{tr}h\,(\Delta f-|\nabla f|^2)dm,\\
 2\int_M\langle\nabla f,\nabla\phi\rangle dm
 &=-2\int_M\phi(\Delta f-|\nabla f|^2)dm .
 \end{aligned}
$$

第一行的 $h(\nabla f,\nabla f)$ 项与 (46.3) 中相应负项相消；后两行合并为
$(\operatorname{tr}h-2\phi)(\Delta f-|\nabla f|^2)$。再与 (46.2) 所给密度变分项合并，即得 (46.5)。证毕。

特别地，若要求测度在每一点固定，则 (46.2) 给 $\phi=\operatorname{tr}h/2$，所以

$$
 \partial_s\mathcal F=-\int_M\langle h,\operatorname{Ric}+\nabla^2 f\rangle dm .
 \tag{46.6}
$$

固定测度变化中，式 (46.6) 是关于 $h$ 的负加权 $L^2$ 配对公式；直接取 $h=-2A$ 与通常 Ricci 流的度量速度并不相同，后者为 $-2\operatorname{Ric}$。两种演化的精确关系将在下文通过微分同胚建立。

## 46.3　共轭热方程及质量守恒

令 $g(t)$ 在闭流形上光滑满足 $\partial_tg=-2\operatorname{Ric}$，则 (46.2) 中未经加权的体积变化为 $\partial_t dV_g=-R dV_g$。记正函数 $u=e^{-f}$。考虑共轭热方程

$$
 \partial_tu=-\Delta u+Ru .
 \tag{46.7}
$$

于是 $\partial_t(u\,dV_g)=-\Delta u\,dV_g$，积分为零，故总质量在时间中恒定。将 (46.7) 改写为 $f$ 的方程，

$$
 \partial_tf=-\Delta f+|\nabla f|^2-R .
 \tag{46.8}
$$

此处“共轭”可直接核对：若 $v$ 解正向热方程 $\partial_t v=\Delta v$，则

$$
 \frac d{dt}\int_Mvu\,dV_g
 =\int_M((\Delta v)u-v\Delta u)\,dV_g=0.
$$

由于 (46.7) 关于 $t$ 是反向抛物型方程，不能任给早端数据便假设其正光滑解存在。实际使用时，应在较晚时刻指定光滑严格正的终端数据 $u(T,\cdot)$，在 $\sigma=T-t$ 下，方程成为 $\partial_\sigma u=\Delta_{g(T-\sigma)}u-R(T-\sigma,\cdot)u$。光滑度量族在紧流形与紧时间段上一致椭圆，势项有界，故为正向线性抛物方程。正性也由比较原理得到：取上界 $B\ge R$ 与初始最小值 $m_0>0$，常空间函数 $m_0e^{-B\sigma}$ 为下解，故解始终严格为正。本章采用闭流形上的线性抛物方程存在性及正性原理作为标准输入，以在给定光滑 Ricci 流的紧时间区间上得到正光滑解。

## 46.4　微分同胚拉回与 F 泛函单调公式

**定理 46.2（Perelman 的 $\mathcal F$ 单调公式）。** 当 $g(t)$ 与 $f(t)$ 分别满足 Ricci 流和 (46.8) 时，

$$
 \boxed{\frac d{dt}\mathcal F(g(t),f(t))
     =2\int_M|\operatorname{Ric}+\nabla^2 f|^2e^{-f}dV_g\ge0.}
 \tag{46.9}
$$

**证明。** 泛函 (46.1) 在同时拉回度量与函数的微分同胚下不变，因标量曲率、梯度范数及密度均自然变换，积分通过换元保持。令 $\Psi_t$ 为随时间向量场 $-\nabla_{g(t)}f(t)$ 的流映射，从某初始时刻的恒等映射起始。闭流形和向量场在紧时间段内的光滑性保证流在该段存在；由时间依赖常微分方程初值唯一性及反向求解，流映射为微分同胚。

按照拉回的导数公式，对拉回后的度量和函数，瞬时变化分别相当于拉回

$$
 h=-2\operatorname{Ric}+\mathcal L_{-\nabla f}g=-2A,\qquad
 \phi=\partial_tf-|\nabla f|^2=-\Delta f-R=-\operatorname{tr}A .
$$

因此 $\operatorname{tr}h/2=\phi$，拉回后的加权测度在每一点固定。将它们代入 (46.6) 得 $2\int|A|^2dm$，再换元回原坐标即为 (46.9)。证毕。

由于测度严格为正且被积函数连续非负，导数为零等价于 $A=0$ 处处成立。在给定时刻，该等号条件即第四十四章的闭稳态梯度孤子方程，应用的是该时刻的空间度量与势函数，而不需先假定整个时间区间的流均稳态。由该章加权曲率恒等式得 $\operatorname{Ric}=0$；再由 $\Delta f=0$ 及闭流形连通性知 $f$ 为常数。反之，这样的数据在该时刻满足等号条件。

## 46.5　最低特征值的变分刻画与单调性

若 $\int e^{-f}dV_g=1$，置 $w=e^{-f/2}$。则 $\int w^2dV_g=1$ 且 $|\nabla f|^2e^{-f}=4|\nabla w|^2$，所以

$$
 \mathcal F(g,f)=\int_M(4|\nabla w|^2+Rw^2)dV_g .
$$

定义

$$
 \lambda_{\mathcal F}(g)=\inf_{\int w^2=1}
       \int_M(4|\nabla w|^2+Rw^2)dV_g,
 \tag{46.10}
$$

其中下确界在实光滑函数上取。由紧连通流形的椭圆谱论及强最大值原理（或强正性原理），Schrödinger 算子 $-4\Delta+R$ 的最低特征值为上述 Rayleigh 商下确界，并存在光滑严格正的归一化最低特征函数。本章使用该标准谱论结论。因此 $\lambda_{\mathcal F}(g)$ 亦是在所有归一化 $f$ 中的 $\mathcal F$ 最小值；变号测试函数不能使 Rayleigh 商低于正最低特征函数的值。

**推论 46.3（最低特征值的单调性及等号）。** 沿闭流形上的光滑 Ricci 流，$\lambda_{\mathcal F}(g(t))$ 非减。若在两个严格不同的时刻取相同值，则该时间段内 Ricci 恒为零。

**证明。** 对晚端 $t_2$ 取正最低特征函数 $w_2$，用 $u_2=w_2^2$ 作为 (46.7) 的终端数据，向早端 $t_1$ 解共轭热方程。由归一性守恒及 (46.9)，

$$
 \lambda_{\mathcal F}(g(t_1))
 \le \mathcal F(g(t_1),f(t_1))
 \le \mathcal F(g(t_2),f(t_2))=\lambda_{\mathcal F}(g(t_2)).
$$

若两端相同，非负积分的时间积分为零，连续性迫使每个时刻 $A=0$，由前述闭稳态刚性知 Ricci 恒零。证毕。

例如给定 Einstein 初始度量 $\operatorname{Ric}_{g_0}=\kappa g_0$，显式取 Ricci 流解 $g(t)=c(t)g_0$，$c(t)=1-2\kappa t>0$。此时 $R=n\kappa/c(t)$ 为空间常数，Rayleigh 商中的梯度项非负，且常函数取等，故最低值为 $n\kappa/c(t)$。其导数为 $2n\kappa^2/c(t)^2\ge0$，与 (46.9) 中归一化常密度所给的平方积分一致。即使初始 Einstein 曲率为负，该谱量仍非减，但其值可以为负；单调性不要求泛函值非负。

## 习题

<div data-mb-exercise="ch46-ex01">

**练习 46.1。** 在固定加权测度的变化中取 $h=2a g$（$a$ 为空间常数）。求 $\phi$，并用第一变分式计算 $\partial_s\mathcal F$；核对它与常数度量缩放的直接计算相符。

</div>

<div data-mb-exercise="ch46-ex02">

**练习 46.2。** 在固定 $g$ 下仅令 $f$ 改变，且要求一阶保持 $\int e^{-f}dV_g=1$。写出一阶驻值的必要方程。解释为何其中的空间常数可以由 $\mathcal F$ 本身确定。

</div>

<div data-mb-exercise="ch46-ex03">

**练习 46.3。** 在 Ricci 流下若 $R$ 空间常数，$u(t)$ 也是空间常数且满足共轭热方程，证明单位质量归一恰为 $u(t)=1/\operatorname{Vol}(M,g(t))$，并核对该函数微分方程。

</div>

<div data-mb-exercise="ch46-ex04">

**练习 46.4。** 初始为二维单位圆球，$\operatorname{Ric}_{g_0}=g_0$。求 $g(t)$、$\lambda_{\mathcal F}(g(t))$ 及其导数的精确表达。

</div>

<div data-mb-exercise="ch46-ex05">

**练习 46.5。** 在同一闭流形初始度量上有两个光滑函数 $f_1,f_2$，各自归一化且均满足 $\operatorname{Ric}+\nabla^2f_i=0$。证明 $f_1=f_2$，并说明这一论证与流的唯一性无关。

</div>

[查看本章题解](SOLUTIONS.md#第四十六章)
