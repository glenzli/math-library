# 第四十六章　让热密度沿 Ricci 流反向演化，为什么曲率能量的变化只剩一个平方

前两章将梯度 Ricci 孤子识别为度量缩放与坐标运动的平衡。本章寻找一个泛函，使这一平衡不再只是微分方程的特例，而能由导数恰为非负平方的恒等式检测出来。关键是度量演化时体积也在变化，所以不能把通常的热方程直接当作密度方程使用；我们先推导加权泛函的第一变分，再把 Ricci 流与共轭热方程结合。

## 46.1 两种变化必须同时计算

设 $M^n$ 是连通闭（紧且无边界）光滑黎曼流形，取光滑正定度量 $g$ 和光滑实函数 $f$，定义

$$
 dm=e^{-f}dV_g,\qquad
 \mathcal F(g,f)=\int_M(R+|\nabla f|^2)\,dm .
 \tag{46.1}
$$

通常归一化使 $\int dm=1$；第一变分公式本身并不依赖这个归一化。符号仍采用 $\Delta=\operatorname{div}\nabla$，$R=\operatorname{tr}_g\operatorname{Ric}$。对任意光滑一参数变化，以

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

说明此式的来源：联络的导数 $C^k{}_{ij}=\partial_s\Gamma^k_{ij}$ 是张量，由度量相容和无挠性得

$$
 C^k{}_{ij}=\frac12g^{k\ell}
   (\nabla_i h_{j\ell}+\nabla_j h_{i\ell}-\nabla_\ell h_{ij}).
$$

曲率算子的导数是联络差在两个方向的协变导数之差，因而
$\partial_s\operatorname{Ric}_{ij}=\nabla_k C^k{}_{ij}-\nabla_j C^k{}_{ik}$。缩并时
$g^{ij}C^k{}_{ij}=\nabla_i h^{ik}-\frac12\nabla^k\operatorname{tr}h$，且 $C^k{}_{ik}=\frac12\nabla_i\operatorname{tr}h$。再将逆度量的变分计入 $R=g^{ij}\operatorname{Ric}_{ij}$，即得 (46.4)。

## 46.2 第一变分：固定测度时出现孤子张量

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

**证明。** 将 (46.2)–(46.4) 代入 (46.1)，得到各点变化以及体积密度的一项。闭流形上应用两次分部积分，并用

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

第一行的正 $h(\nabla f,\nabla f)$ 正好抵消 (46.3) 的负项，后两行合并为
$(\operatorname{tr}h-2\phi)(\Delta f-|\nabla f|^2)$。与 (46.2) 中原能量密度乘法项一起，恰为 (46.5)。证毕。

特别地，若要求测度在每一点固定，则 (46.2) 给 $\phi=\operatorname{tr}h/2$，所以

$$
 \partial_s\mathcal F=-\int_M\langle h,\operatorname{Ric}+\nabla^2 f\rangle dm .
 \tag{46.6}
$$

这并不表示 Ricci 流自身就是在固定测度直接取 $h=-2A$，因为 Ricci 流的真实速度是 $-2\operatorname{Ric}$。下一节将用坐标变换说明两者严格的联系。

## 46.3 反向热方程与测度守恒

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

因为 (46.7) 关于 $t$ 是反向抛物型，不能任意给早端数据然后假定有正光滑解。实际使用时在较晚时间指定正的终端 $u$，变更时间变量后就是通常的线性正向热方程；闭流形的线性抛物方程存在性与正性原理保证在给定光滑 Ricci 流的紧时间段上得到正解。我们将这一标准抛物方程结论作为输入。

## 46.4 用微分同胚消去密度漂移

**定理 46.2（Perelman 的 $\mathcal F$ 单调公式）。** 当 $g(t)$ 与 $f(t)$ 分别满足 Ricci 流和 (46.8) 时，

$$
 \boxed{\frac d{dt}\mathcal F(g(t),f(t))
     =2\int_M|\operatorname{Ric}+\nabla^2 f|^2e^{-f}dV_g\ge0.}
 \tag{46.9}
$$

**证明。** 泛函 (46.1) 在同时拉回度量与函数的微分同胚下不变，因标量曲率、梯度范数及密度均自然变换，积分通过换元保持。令 $\Psi_t$ 为随时间向量场 $-\nabla_{g(t)}f(t)$ 的流映射，从某初始时刻的恒等映射起始。闭流形和光滑性保证在所考虑紧时间段内存在这种微分同胚。

按照拉回的导数公式，对拉回后的度量和函数，瞬时变化分别相当于拉回

$$
 h=-2\operatorname{Ric}+\mathcal L_{-\nabla f}g=-2A,\qquad
 \phi=\partial_tf-|\nabla f|^2=-\Delta f-R=-\operatorname{tr}A .
$$

因此 $\operatorname{tr}h/2=\phi$，拉回后的加权测度在每一点固定。将它们代入 (46.6) 得 $2\int|A|^2dm$，再换元回原坐标即为 (46.9)。证毕。

导数为零当且仅当 $A=0$ 处处成立，因为积分测度严格为正且被积函数连续非负。若给定时刻这一等号在闭流形上成立，便是第四十四章的稳态梯度孤子方程。该章的加权曲率恒等式给 $\operatorname{Ric}=0$；再由 $\Delta f=0$ 与闭连通性推出 $f$ 为常数。反之这样的数据当然在该时刻取得等号。

## 46.5 把任意正密度优化为一个谱量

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

其中下确界在实光滑函数上取。紧连通流形上 Schrödinger 算子 $-4\Delta+R$ 的最低特征值恰为该 Rayleigh 下确界，且有光滑严格正的归一特征函数。这里采用紧流形椭圆谱论及强最大值原理的这一标准结论。因此 $\lambda_{\mathcal F}(g)$ 也等于在所有归一化 $f$ 上的 $\mathcal F$ 最小值；允许变号的测试函数不会降低到正特征函数的值以下。

**推论 46.3。** 沿闭流形上的光滑 Ricci 流，$\lambda_{\mathcal F}(g(t))$ 非减。若在两个严格不同的时刻取相同值，则该时间段内 Ricci 恒为零。

**证明。** 对晚端 $t_2$ 取正最低特征函数 $w_2$，用 $u_2=w_2^2$ 作为 (46.7) 的终端数据，向早端 $t_1$ 解共轭热方程。由归一性守恒及 (46.9)，

$$
 \lambda_{\mathcal F}(g(t_1))
 \le \mathcal F(g(t_1),f(t_1))
 \le \mathcal F(g(t_2),f(t_2))=\lambda_{\mathcal F}(g(t_2)).
$$

若两端相同，非负积分的时间积分为零，连续性迫使每个时刻 $A=0$，由前述闭稳态刚性知 Ricci 恒零。证毕。

例如初始 Einstein 度量满足 $\operatorname{Ric}_{g_0}=\kappa g_0$ 时，$g(t)=c(t)g_0$，$c(t)=1-2\kappa t>0$。此时 $R=n\kappa/c(t)$ 为常数，Rayleigh 式中梯度项非负且常数函数取等，所得最低值即 $n\kappa/c(t)$。求导为 $2n\kappa^2/c(t)^2\ge0$，与 (46.9) 中归一化常密度的平方积分吻合。负 Einstein 曲率下该谱量也非减，但仍可能保持负值：单调公式从未声称泛函本身非负。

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
