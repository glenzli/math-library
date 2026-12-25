# 第一百二十一章 Morse–Bott 驻相、临界流形的法向 Hessian 与余维衰减

上一章的驻相定理适用于孤立非退化临界点，衰减次数由空间维数决定。然而某些相位在一整条曲线或高维子流形上梯度都为零，沿切方向不存在相位变化，只有法向方向发生二次振荡。此时正确的衰减次数由临界流形的余维决定。本章建立这种干净驻相的公式，并解释主项为何是临界流形上的加权几何积分。

## 121.1 临界流形与法向非退化条件

设 $\phi$ 是定义在开集 $U\subset\mathbb R^d$ 上的光滑实函数，$a\in C_c^\infty(U)$。假设在振幅支撑的一个邻域内，所有有关临界点形成有限个互不相交的光滑紧嵌入子流形 $M_\nu$，无边界。允许各分支维数 $k_\nu$ 不同。可以将每个分支看作连通（若有多个连通分量，分别编号）。

Morse–Bott 条件是对任意 $p\in M_\nu$，

$$
\nabla\phi(p)=0,\qquad \ker D^2\phi(p)=T_pM_\nu .
$$

由于在 $M_\nu$ 上梯度为零，沿任何光滑路径的相位导数也为零，因此连通分支上 $\phi$ 为常数 $\phi_\nu$。此外在临界流形上一阶梯度恒零，沿切向对梯度求导得到 $D^2\phi(p)v=0$ 对 $v\in T_pM_\nu$。Hessian 对称，故在正交分解 $T_pM_\nu\oplus N_pM_\nu$ 中只在法向子空间有可能非零的块，记这个限制为 $H_\nu^\perp(p)$。核条件等价于该法向 Hessian 非退化，矩阵在正交法向基中的行列式绝对值和签名与正交基选择无关；其签名在连通分支上常数，记 $\sigma_\nu$。令余维 $r_\nu=d-k_\nu$。以下考虑有振荡的情形 $r_\nu\ge1$；若相位在整个开区域恒定，则该区域的积分只是常数相位乘振幅积分，不需要法向驻相。

## 121.2 局部法向坐标与参数 Morse 变换

固定某个分支 $M$ 的点。选局部参数 $s\in\mathbb R^k$ 表示 $\Gamma(s)\in M$，在足够小的坐标邻域取光滑的正交单位法向标架 $n_1(s),\ldots,n_r(s)$（可以从局部法向独立向量经光滑 Gram–Schmidt 得到）。于是

$$
x=\Psi(s,y)=\Gamma(s)+\sum_{\alpha=1}^r y_\alpha n_\alpha(s)
$$

在 $y=0$ 附近由逆函数定理给局部微分同胚；其雅可比绝对值记 $J_\Psi(s,y)$。在 $y=0$，法向单位基与切向参数导数正交，因此

$$
J_\Psi(s,0)=\sqrt{\det g(s)},\qquad
g_{ij}(s)=\langle\partial_i\Gamma(s),\partial_j\Gamma(s)\rangle .
$$

这里 $\sqrt{\det g(s)}ds$ 正是 $M$ 的诱导体积元。取 $\widetilde\phi(s,y)=\phi(\Psi(s,y))$，因 $\partial_y\widetilde\phi(s,0)=0$、$\widetilde\phi(s,0)=\phi_M$，沿法向 Taylor 积分公式给

$$
\widetilde\phi(s,y)=\phi_M+\tfrac12 y^\mathsf T B(s,y)y,\qquad B(s,0)=H^\perp(\Gamma(s))
$$

（右式用上述法向标架表示）。$B(s,y)$ 光滑实对称，并在小邻域内非退化。上一章对实对称矩阵的光滑 $LDL^\mathsf T$ 消元，同样可以在参数 $(s,y)$ 上进行：先在中心点选正交基使中心矩阵对角，而后缩小邻域使全部枢轴非零且符号不变。于是可找到光滑可逆 $S(s,y)$ 与固定签名对角阵 $J$，满足 $B=S^\mathsf T J S$。参数变换

$$
(s,y)\longmapsto(s,v),\qquad v=S(s,y)y
$$

保留切参数，其关于 $y$ 在零点的导数为 $S(s,0)$；由逆函数定理在局部为微分同胚，且相位变为 $\phi_M+v^\mathsf T Jv/2$。在法向零点处有 $|\det S(s,0)|=\sqrt{|\det H^\perp(\Gamma(s))|}$。这就是参数依赖的 Morse 局部变换；不需要沿切向做驻相，因为相位在临界流形上已经完全平坦。

## 121.3 余维驻相公式

**定理（Morse–Bott 驻相）。** 在第1节假设下，对 $\lambda\ge1$，

$$
\begin{aligned}
\int e^{i\lambda\phi(x)}a(x)\,dx
&=\sum_\nu (2\pi/\lambda)^{r_\nu/2}
e^{i\lambda\phi_\nu+i\pi\sigma_\nu/4}
\int_{M_\nu}\frac{a(p)}{|\det H_\nu^\perp(p)|^{1/2}}\,d\sigma(p)
+\mathcal R(\lambda),\\
|\mathcal R(\lambda)|&\le \sum_\nu C_\nu\lambda^{-r_\nu/2-1}+C_N\lambda^{-N},
\end{aligned}
$$

其中 $d\sigma$ 为诱导体积元，最后的无驻点余项可取任意正整数 $N$。若所有分支余维均为 $r$，可简写余项为 $O(\lambda^{-r/2-1})$。

**证明。** 借有限光滑单位分解覆盖临界流形邻域，选各局部截断振幅紧支撑在上节坐标及变量变换适用的图中。剩余振幅的支撑无临界点，上一章积分分部给 $O(\lambda^{-N})$。在某临界分支的图内经过两次换元，局部积分为

$$
e^{i\lambda\phi_M}\int_{\mathbb R^k}\int_{\mathbb R^r}
e^{i\lambda v^\mathsf T Jv/2}b(s,v)\,dv\,ds ,
$$

$b$ 为联合光滑紧支撑函数。固定 $s$，对法向内积分使用上一章二次驻相的 $N=1$ 展开；主项为 $(2\pi/\lambda)^{r/2}e^{i\pi\sigma(J)/4}b(s,0)$，误差控制为 $C\lambda^{-r/2-1}\int|\xi|^2|\widehat b(s,\xi)|d\xi$，其中 Fourier 变换只针对 $v$。

这一误差可以在 $s$ 上积分并保持同一量级：$b$ 的支撑在两个变量均固定紧集，且每个有限阶法向导数一致有界。重复法向积分分部可使 $\widehat b(s,\xi)$ 在 $|\xi|\to\infty$ 一致快速衰减，所以 $\int|\xi|^2|\widehat b(s,\xi)|d\xi$ 对所有 $s$ 一致有界，在 $s$ 的固定紧支撑外为零。若原局部振幅为 $a_\chi=\chi a$，则

$$
b(s,0)=\frac{\chi(\Gamma(s))a(\Gamma(s))\sqrt{\det g(s)}}{|\det H^\perp(\Gamma(s))|^{1/2}}.
$$

故积分主项转换为临界流形上对应截断的几何积分。事实上 $\sqrt{\det g}$ 来自第一个坐标变换，法向 Hessian 的逆平方根来自第二个变换，二者不能混淆。将临界图的局部主项求和，由单位分解恢复整个分支的积分，有限误差求和即得公式。证毕。

当临界流形余维为 $r$ 时，只有 $r$ 个法向振荡方向产生 Gaussian 型的 $\lambda^{-r/2}$ 因子；切向的 $k$ 个自由方向只进入主项积分。这解释了干净驻相为什么可以比孤立驻点衰减得慢。若该几何积分本身为零，主项同样可能消失，不能从阶数公式自动推出下界。

## 121.4 球面驻点的显式例子

取 $d\ge2$，相位

$$
\phi(x)=\tfrac12(|x|^2-1)^2
$$

和支撑于环带 $1/2<|x|<3/2$ 的光滑紧支撑振幅 $a$。梯度为 $2(|x|^2-1)x$，所以该环带的临界集恰为单位球面 $S^{d-1}$。Hessian 为 $4xx^\mathsf T+2(|x|^2-1)I$，在单位球面为 $4xx^\mathsf T$。它在切空间上为零，在单位法向 $x$ 上的特征值为四。因此余维一，签名 $+1$，相位值为零。应用定理得

$$
\int e^{i\lambda(|x|^2-1)^2/2}a(x)\,dx
=
\frac12(2\pi/\lambda)^{1/2} e^{i\pi/4}
\int_{S^{d-1}} a\,d\sigma
+O(\lambda^{-3/2}).
$$

这里主项指数与环境维数无关，正因为球面临界集只有一个法向方向在振荡。若 $a(x)=A(|x|)$，用极坐标独立核对：径向积分为 $\lvert S^{d-1}\rvert\int e^{i\lambda(r^2-1)^2/2}A(r)r^{d-1}dr$，在 $r=1$ 的二阶导数为四，应用一维驻相同样得到上述结果。这还说明诱导球面体积元的因子必不可少。

## 121.5 退化模型与余维公式的适用边界

仅仅知道临界流形的维数还不够。例如在 $\mathbb R^2$ 取 $\phi(x,y)=y^4$、$a(x,y)=b(x)c(y)$，其中两个振幅都光滑紧支撑。临界集是 $y=0$ 的一条直线，却有 $\partial_y^2\phi(x,0)=0$，不满足法向非退化。此时 $\int e^{i\lambda y^4}c(y)dy$ 的稳定衰减量级由四阶导数引理给 $O(\lambda^{-1/4})$，不能直接套用余维一的 $\lambda^{-1/2}$ 驻相式。可用简单相干尺度看到退化效应：取某个非负、非零 $c_0\in C_c^\infty(-1/2,1/2)$，令 $c_\lambda(y)=c_0(\lambda^{1/4}y)$，则

$$
\int e^{i\lambda y^4}c_\lambda(y)dy
=\lambda^{-1/4}\int e^{iv^4}c_0(v)dv,
$$

且右端常数实部严格正。这个随 $\lambda$ 缩放的振幅例子显示法向振荡的天然尺度为 $\lambda^{-1/4}$。它不声称对所有固定振幅都有非零同阶首项，也不将此例当成满足 Morse–Bott 假设的反例；而是明确指出必须先判别法向 Hessian 是否非退化才能选择方法。

## 习题

<div data-mb-exercise="ch121-ex01">

证明 Morse–Bott 条件蕴涵切向 Hessian 为零、相位沿连通临界流形为常数，同时解释法向签名为何在连通分支上不变。

</div>

<div data-mb-exercise="ch121-ex02">

推导局部法向参数的体积雅可比 $J_\Psi(s,0)$，再核对参数 Morse 变换在法向零点的雅可比因子。

</div>

<div data-mb-exercise="ch121-ex03">

从二次驻相展开建立干净驻相公式，特别说明法向 Fourier 余项在切参数上的一致可积性。

</div>

<div data-mb-exercise="ch121-ex04">

对球面临界集相位 $\phi(x)=\tfrac12(|x|^2-1)^2$ 算出法向 Hessian、签名和完整主项，并用径向振幅极坐标积分核对。

</div>

<div data-mb-exercise="ch121-ex05">

对退化相位 $y^4$ 验证法向 Hessian 失败，计算缩放振幅的相干积分，并说明为什么该计算不能证明任意固定振幅具有同一非零主项。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十一章)
