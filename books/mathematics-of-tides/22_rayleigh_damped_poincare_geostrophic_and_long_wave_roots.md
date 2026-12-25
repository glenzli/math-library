# 第二十二章　有摩擦的旋转浅水里，原来静止的地转模态怎样消失

[第四章](04_rotating_shallow_water_and_poincare_modes.md)的无耗散模型里，一份不随时间变化的位涡保留了静止水面。而[上一章](21_damped_rotating_tidal_velocity_and_rotary_resonance.md)说，空间均匀流速在摩擦下会消失。把自由面与速度重新连起来以后，原来不动的地转支也会慢慢消失，但它的时标不能从空间均匀的速度衰减直接抄过来。

## 22.1　动能耗掉了，位涡账也不再闭合

考虑周期矩形上、等深 $H>0$ 的常 $f$ 旋转浅水线性模型，重力加速度 $g>0$，波速 $c=\sqrt{gH}$，Rayleigh 阻尼 $\gamma>0$，仅作用于水平速度。采用第四章的 $J(u,v)=(-v,u)$，模型无外力时为
$$
  \eta_t+H\operatorname{div}\mathbf U=0,\qquad
  \mathbf U_t+fJ\mathbf U+\gamma\mathbf U=-g\nabla\eta .
 \tag{22.1}
$$
$f,\gamma$ 都有时间倒数的量纲，仍取小扰动、长水平尺度、近似等深的模型，并不据此给实际海域作精确预报。对光滑解，将两式分别乘以 $g\eta,H\mathbf U$ 再积分，得
$$
 \frac{d}{dt}\,\frac12\int(g\eta^2+H|\mathbf U|^2)
                      =-\gamma H\int|\mathbf U|^2 .
 \tag{22.2}
$$
Coriolis 项不作功，周期的重力能流相消。将动量式取旋度，记 $\zeta=v_x-u_y$，给 $\zeta_t+f\operatorname{div}\mathbf U=-\gamma\zeta$。因此第四章的归一化位涡 $Q=\zeta-(f/H)\eta$ 现在满足
$$
                            Q_t=-\gamma\zeta .
 \tag{22.3}
$$
右端是涡度而非 $Q$，阻尼并不只是给原先的位涡方程加一个比例衰减项。

## 22.2　非零空间波数的三个时间根

在波数 $\mathbf k$ 的复 Fourier 模态上，令 $K=|\mathbf k|>0$；速度的正交方向为 $\mathbf k/K$ 和 $J\mathbf k/K$。将水位与两个速度系数分别乘 $\sqrt g,\sqrt H,\sqrt H$，得到能量归一变量 $X=(e,u,v)^\mathsf T$，其无外力矩阵为
$$
     X'=AX,\qquad
     A=\begin{pmatrix}
          0&-icK&0\\
          -icK&-\gamma&f\\
          0&-f&-\gamma
        \end{pmatrix}.
$$
复系数能量为 $\|X\|_2^2/2$。物理实解由共轭波数对应的复模式合成。

**定理 22.1（耗散谱与弱摩擦极限）。** 记 $\Omega=\sqrt{f^2+c^2K^2}$。时间指数 $\lambda$ 的特征方程为
$$
          p_{\gamma,K}(\lambda)=
               \lambda[(\lambda+\gamma)^2+f^2]
                   +c^2K^2(\lambda+\gamma)=0 .
 \tag{22.4}
$$
当 $\gamma>0$ 时，三根实部均严格负。固定 $K>0$、$f$、$c$ 而令 $\gamma\downarrow0$，从无阻尼静止支及两振荡支连续延拓的根为
$$
 \begin{aligned}
  \lambda_{\rm b}(\gamma)
        &=-\gamma\frac{c^2K^2}{\Omega^2}+O(\gamma^2),\\
  \lambda_\pm(\gamma)
        &=\pm i\Omega-\gamma\frac{2f^2+c^2K^2}{2\Omega^2}+O(\gamma^2).
 \end{aligned}
 \tag{22.5}
$$

**证明。** 展开 $\det(\lambda I-A)$ 即得三次式。若 $Ax=\lambda x$ 且 $x=(e,u,v)\ne0$，则
$\operatorname{Re}\lambda\,\|x\|_2^2=-\gamma(|u|^2+|v|^2)$。如有实部为零的根，必有 $u=v=0$，由第二行得 $cKe=0$，矛盾。无阻尼多项式为 $\lambda(\lambda^2+\Omega^2)$，根均简单，所以隐函数定理给各自的光滑分支。求导 $\lambda'=-\partial_\gamma p/\partial_\lambda p$；在 $\gamma=0$ 时两个偏导分别为 $2\lambda^2+c^2K^2$ 和 $3\lambda^2+\Omega^2$。分别在零与 $\pm i\Omega$ 代入即得 (22.5)。$\square$

若 $f\ne0$、$cK\ll |f|$，从地转模态延拓的衰减率远小于 $\gamma$；两振荡支的领先衰减率却接近 $\gamma$。这是因为长波地转部分的大部分能量在水位，而 Rayleigh 阻尼只直接耗掉速度项。可独立核对一阶系数：无阻尼地转模态在能量变量中是 $(e,0,i(cK/f)e)$，其动能占全部的比例为 $c^2K^2/\Omega^2$。若 $f=0$，所谓静止支原来是纯横向速度，(22.5) 第一行便变为 $\lambda_{\rm b}=-\gamma+O(\gamma^2)$，实际上等于 $-\gamma$。

## 22.3　固定摩擦的长波展开

还可在 $\gamma>0$ 固定时取 $K\downarrow0$。此时在 $K=0$ 附近，$\lambda=0$ 是简单根，因为
$\partial_\lambda p_{\gamma,0}(0)=\gamma^2+f^2>0$。以 $K^2$ 作变量用隐函数定理，
$$
 \lambda_{\rm slow}(K)
       =-\frac{c^2\gamma}{\gamma^2+f^2}\,K^2+O(K^4).
 \tag{22.6}
$$
其余两根在 $K\downarrow0$ 时趋向 $-\gamma\pm if$，即便 $f=0$ 两根重合，也由多项式分解出慢根后对剩余二次式取极限得到。式 (22.6) 的正系数具有扩散率的量纲。一个可核对的来源是：在低频动量里略掉 $\mathbf U_t$，得到
$\mathbf U_{\rm qs}=-g(\gamma I-fJ)\nabla\eta/(\gamma^2+f^2)$，因 $\operatorname{div}(J\nabla\eta)=0$，代回质量式即给这份扩散率。略掉动量导数是模型化说明；实际长期谱分支的展开由 (22.4) 保证。

例如 $c=|f|=1$、固定 $K=1/3$ 时，从 (22.5) 得慢支领先衰减率 $\gamma/10$，显著慢于振荡支的 $19\gamma/20$。如果反过来固定 $\gamma$ 再让波长增长，慢支时标还会随 $K^{-2}$ 延长。恰在 $K=0$，平均水位守恒而均匀速度按 $e^{-\gamma t}$ 衰减；不能把平均水位也当作一个会被摩擦拉回零的模式。

## 习题

<div data-mb-exercise="ch22-ex01">

**22.1　无旋转时的精确因式。** 令 $f=0$，写出 (22.4) 的三个根，并指出哪个是纯横向速度，另两个怎样由 $K$ 相对于 $\gamma/(2c)$ 的大小决定是否有振荡。

</div>

<div data-mb-exercise="ch22-ex02">

**22.2　同一个阻尼加在哪两份能量上。** 给定非零 $f,K$，验证无阻尼的地转向量 $(e,0,i(cK/f)e)$ 的动能占比。对一个非零频 Poincaré 模态，求动能占比并与 (22.5) 的一阶衰减系数比较。

</div>

<div data-mb-exercise="ch22-ex03">

**22.3　长波扩散率随摩擦强度怎样变化。** 对固定非零 $f$、固定 $c$，将 (22.6) 的扩散率视为 $\gamma>0$ 的函数，求其最大值和对应阻尼。说明这与“固定波数的速度衰减随 $\gamma$ 越大越快”是否是一回事。

</div>

<div data-mb-exercise="ch22-ex04">

**22.4　退化的零波数。** 直接在 (22.1) 取空间均匀初态，写 $\eta(t)$ 和复速度 $w(t)=u(t)+iv(t)$。核算 (22.3) 与这一解是否相容。

</div>

<div data-mb-exercise="ch22-ex05">

**22.5　无阻尼先取与长波先取。** 对 $f\ne0$，比较先在 $\gamma=0$ 附近展开弱阻尼慢根并再取小 $K$，和先展开小 $K$ 后再取小 $\gamma$ 时，两种领先系数在二者都小时怎样相接。不要将此比较当成任意参数联动的统一余项。

</div>

[查看习题解答](SOLUTIONS.md#第二十二章)
