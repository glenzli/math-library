# 第四十九章　让梯度能量的指数从一走向无穷，扭转泛函怎样连接 Cheeger 常数与离边界的距离

上一章的非线性 Talenti 比较给出每个 $p>1$ 的等体积球上界，尤其是单位载荷的 $p$-扭转解。本章进一步从其弱方程建立精确变分原理，与第一 $p$-Laplace 特征值相联系，并研究两个相反的指数极限：当 $p$ 向一下降时，能量越来越接近总变差，最后由 Cheeger 的周长体积比控制；当 $p$ 趋无穷时，高梯度被强烈惩罚，解本身趋向离边界的距离函数。这些极限需要不同的归一化，不能将 $p$-扭转泛函原样代入两个端点。

## 49.1 扭转泛函的精确变分等价

沿用上一章光滑有界连通域 $\Omega\subset\mathbb R^d$、体积 $V$、$p>1$、$q=p/(p-1)$。令 $u_p$ 为单位载荷问题

$$
 -\Delta_p u_p=1,\qquad u_p|_{\partial\Omega}=0,\qquad
 T_p(\Omega)=\int_\Omega u_p\,dx,
$$

其中 $\Delta_p=\operatorname{div}(|\nabla u|^{p-2}\nabla u)$。强最大值原理给内部 $u_p>0$；弱式取 $u_p$ 自身作测试得

$$
 \int_\Omega|\nabla u_p|^p=\int_\Omega u_p=T_p>0.
 \tag{49.1}
$$

对任意非零 $w\in W_0^{1,p}(\Omega)$，将 $|w|$ 代入弱方程，并用 Hölder，

$$
 \int_\Omega|w|
 =\int_\Omega |\nabla u_p|^{p-2}\nabla u_p\cdot\nabla |w|
 \le T_p^{(p-1)/p}\left(\int_\Omega|\nabla w|^p\right)^{1/p}.
$$

取 $w=u_p$ 恰使不等式取等。因此

$$
 \boxed{
 T_p^{(p-1)/p}=\sup_{0\ne w\in W_0^{1,p}}
      \frac{\int|w|}{(\int|\nabla w|^p)^{1/p}},
 \qquad
 T_p^{p-1}=\sup_{0\ne w\in W_0^{1,p}}
      \frac{(\int|w|)^p}{\int|\nabla w|^p}.}
 \tag{49.2}
$$

这说明扭转 $T_p$ 本身并不直接等于后一 Rayleigh 型商；它必须取 $p-1$ 次幂。另一等价最大化写法由 (48.1) 的变分定义给出：

$$
 \sup_{w\in W_0^{1,p}}\left(\int w-\frac1p\int|\nabla w|^p\right)
     =\left(1-\frac1p\right)T_p .
 \tag{49.3}
$$

它的唯一最大点正是 $u_p$。

## 49.2 尺度换元与球体的精确常数

设 $\Omega_\rho=\rho\Omega$，$\rho>0$。若 $u_p$ 解原域，定义 $v(x)=\rho^q u_p(x/\rho)$，则梯度乘 $\rho^{q-1}=\rho^{1/(p-1)}$，向量通量乘 $\rho$，散度的尺度再乘 $\rho^{-1}$，故 $v$ 解新域上的同一单位载荷问题（可以直接在弱式换元验证）。所以

$$
 T_p(\Omega_\rho)=\rho^{d+q}T_p(\Omega),\qquad
 \|v\|_\infty=\rho^q\|u_p\|_\infty .
 \tag{49.4}
$$

球上用 (48.10)，直接积分

$$
 \begin{aligned}
 T_p(B_R)
 &=d\omega_d\int_0^R
      \frac{d^{-1/(p-1)}}q (R^q-r^q)r^{d-1}\,dr\\
 &=\boxed{\frac{\omega_d d^{-1/(p-1)}}{d+q}R^{d+q}.}
 \end{aligned}
 \tag{49.5}
$$

上一章逐体积重排严格给等体积球最大 $p$-扭转（且仅球取等），故对于任意这样的 $\Omega$，

$$
 \boxed{T_p(\Omega)\le
 \frac{d^{-1/(p-1)}}{d+q}\omega_d^{-q/d}V^{1+q/d}.}
 \tag{49.6}
$$

在 $p=2$ 时回到 $T_2(B_R)=\omega_dR^{d+2}/[d(d+2)]$，平面情形为 $\pi R^4/8$。该常数来自真实球解而不是优化后估计，所以是锐的。

## 49.3 与第一 $p$-Laplace 特征值的双边关系

定义第一特征值

$$
 \lambda_{1,p}(\Omega)=\inf_{w\in W_0^{1,p},\,w\ne0}
           \frac{\int |\nabla w|^p}{\int |w|^p}>0.
$$

正性由 Poincaré 不等式给出。以 $u_p$ 作测试并应用 Hölder，

$$
 \lambda_{1,p}\le\frac{T_p}{\int u_p^p}
     \le\frac{V^{p-1}}{T_p^{p-1}}.
 \tag{49.7}
$$

后一个不等式严格，因为 $u_p$ 连续、内部正且边界为零，不可能几乎处处为常数；Hölder 的常数条件不能满足。

另一方向可用 Picone 型估计得到。取任意 $\phi\in C_c^\infty(\Omega)$，$v=u_p+\varepsilon>0$。将 $|\phi|^p/v^{p-1}$ 代入单位载荷弱方程（它有紧支撑，分母有正下界，Sobolev 链式法则使之合法）。直接计算并用 Hölder 的 Young 形式，对非负 $a,b$ 有 $pa^{p-1}b-(p-1)a^p\le b^p$，取 $a=|\phi||\nabla u_p|/v$、$b=|\nabla\phi|$，

$$
 \begin{aligned}
 |\nabla u_p|^{p-2}\nabla u_p\cdot
     \nabla\left(\frac{|\phi|^p}{v^{p-1}}\right)
 &\le p\,a^{p-1}b-(p-1)a^p\le b^p .
 \end{aligned}
$$

其中第一项使用向量内积上界，第二项来自对分母求导，$\nabla v=\nabla u_p$。积分后弱方程给

$$
 \int_\Omega \frac{|\phi|^p}{(u_p+\varepsilon)^{p-1}}
       \le\int_\Omega|\nabla\phi|^p .
$$

左边至少为 $(\|u_p\|_\infty+\varepsilon)^{1-p}\int|\phi|^p$。令 $\varepsilon\downarrow0$ 后，在 $C_c^\infty$ 上取 Rayleigh 下确界（由 $W_0^{1,p}$ 的密度与范数连续性等于原下确界），得到

$$
 \boxed{\|u_p\|_\infty^{\,1-p}\le\lambda_{1,p}(\Omega)
       < V^{p-1}/T_p(\Omega)^{p-1}.}
 \tag{49.8}
$$

两端分别使用最大高度与总积分；不能将两者混用，也不能把 (49.6) 的球最优性直接转为固定体积上谱积 (49.7) 的球最优性。该谱积上界和域优化是不同的问题。

## 49.4 当 $p\downarrow1$ 时的 Cheeger 极限

定义变分 Cheeger 常数（使用整个空间周长约定的相应定义）

$$
 h(\Omega)=\inf_{\substack{0\ne\phi\in C_c^\infty(\Omega)\\\phi\ge0}}
                 \frac{\int_\Omega|\nabla\phi|}{\int_\Omega\phi}.
 \tag{49.9}
$$

它严格正且有限：由将测试函数零延拓至 $\mathbb R^d$ 的余面积、等周下界 $P(E)\ge d\omega_d^{1/d}|E|^{1-1/d}\ge d\omega_d^{1/d}V^{-1/d}|E|$，再层积分得下界 $d\omega_d^{1/d}V^{-1/d}$；任取非零光滑紧支撑函数给有限上界。由余面积及 Sard，(49.9) 也等于 $\inf_{E\Subset\Omega} P(E)/|E|$，此处下确界可在非空光滑紧含开集（允许多个分量）中取：一方向使用测试函数的几乎全部正则水平集，另一方向将光滑紧含域的指标函数平滑卷积（支撑仍在 $\Omega$）逼近，其积分和总变差趋于体积和周长。我们采用这一变分定义，避免在粗糙边界上对不同的边界周长约定作未经证明的等价声明。

对任意 $\phi\in W_0^{1,p}(\Omega)$，按光滑紧支撑逼近及绝对值链式法则，$\int|\phi|\le h(\Omega)^{-1}\int|\nabla\phi|$。再由 Hölder，

$$
 \frac{\int|\phi|}{\|\nabla\phi\|_p}
       \le\frac{V^{1-1/p}}{h(\Omega)} .
$$

因此由变分恒等式 (49.2)，

$$
 \limsup_{p\downarrow1}T_p^{(p-1)/p}\le h(\Omega)^{-1}.
$$

反向对任一固定非零光滑非负紧支撑测试 $\phi$，因 $|\nabla\phi|$ 有界、支撑有限且 $p\downarrow1$，有 $\|\nabla\phi\|_p\to\int|\nabla\phi|$。式 (49.2) 的上确界至少是这个试探函数的商，于是

$$
 \liminf_{p\downarrow1}T_p^{(p-1)/p}
      \ge\frac{\int\phi}{\int|\nabla\phi|}.
$$

对所有这样的 $\phi$ 取上确界便得 $1/h(\Omega)$。这证明精确的归一极限

$$
 \boxed{\lim_{p\downarrow1}T_p(\Omega)^{(p-1)/p}=1/h(\Omega),
 \qquad \lim_{p\downarrow1}T_p(\Omega)^{p-1}=1/h(\Omega).}
 \tag{49.10}
$$

后一式来自将前一正实数极限取趋于一的指数 $p$。这并未声称原 $T_p$ 有有限正极限；其尺度幂随 $q\to\infty$ 变化，恰需上述幂归一。

球的 Cheeger 数为 $d/R$：由刚才的等周下界知 $h(B_R)\ge d/R$，取半径 $R'<R$ 的内球作紧含域并令 $R'\uparrow R$ 给反向界。将 (49.5) 取 $p-1$ 次幂，注意 $q(p-1)=p\to1$，且 $(d+q)^{p-1}\to1$（其对数是 $(p-1)\log(d+q)\to0$），得 $T_p(B_R)^{p-1}\to R/d$，与 (49.10) 相符。

## 49.5 当 $p\to\infty$ 时解趋于边界距离

定义 $\delta(x)=\operatorname{dist}(x,\partial\Omega)$ 于 $\bar\Omega$，它在闭域连续且 $1$-Lipschitz，边界为零；也可以将其在域外置零，得到全空间的 $1$-Lipschitz 函数。光滑域上这种零迹 Lipschitz 函数属于每个有限 $p$ 的 $W_0^{1,p}(\Omega)$。

**定理 49.1（无穷指数的扭转极限）。** 在上述光滑有界连通域上，

$$
 \boxed{u_p\longrightarrow\delta
    \quad\text{在 }\bar\Omega\text{ 上一致},\qquad
 T_p(\Omega)\longrightarrow\int_\Omega\delta(x)\,dx
    \quad(p\to\infty).}
 \tag{49.11}
$$

**证明。** 首先，(49.6) 的右侧在 $p\ge2$ 时有统一有限上界（$q\in(1,2]$，域体积及维数固定）。故 $T_p$ 一致有界。对任意固定整数 $r>d$、$p\ge r$，利用 (49.1) 和 Hölder，

$$
 \|\nabla u_p\|_{L^r(\Omega)}
 \le V^{1/r-1/p}T_p^{1/p}.
 \tag{49.12}
$$

从 $T_p$ 的统一上界知右侧序列的上极限至多 $V^{1/r}$。由固定的 $W_0^{1,r}$ Poincaré 不等式及紧 Sobolev–Morrey 嵌入，沿任何 $p\to\infty$ 的序列都可提取子列，使 $u_p$ 一致收敛于闭域连续函数 $u_\infty$。对所有较大的整数 $r$，固定 $r$ 再取弱收敛子列（或作对角提取），由于一致极限已固定，弱极限为同一函数，故 $u_\infty\in W_0^{1,r}$ 且梯度范数 $\|\nabla u_\infty\|_r\le V^{1/r}$。若 $|\nabla u_\infty|>1+\eta$ 在正测集上发生，对上述整数 $r\to\infty$ 取范数便矛盾。因此 $\|\nabla u_\infty\|_\infty\le1$。

将 $u_\infty$ 零延拓为全空间函数；因为它属于 $W_0^{1,r}$，延拓无边界跳跃项，且梯度在域外为零。有限体积和一致有界性以及上面的梯度估计使这个延拓属于 $W^{1,\infty}(\mathbb R^d)$，其连续代表全空间 $1$-Lipschitz（例如可先卷积后用梯度界，再取连续极限）。再利用 $u_\infty\ge0$ 和边界上零值，得到

$$
 0\le u_\infty(x)\le\delta(x).
$$

另一方向，将可行的 $\delta$ 代入变分原理 (49.3)。因 $|\nabla\delta|\le1$ 几乎处处，

$$
 (1-1/p) T_p
 \ge\int_\Omega\delta-\frac1p\int|\nabla\delta|^p
 \ge\int_\Omega\delta-\frac Vp.
$$

对子列令 $p\to\infty$，由一致收敛得 $\int_\Omega u_\infty\ge\int_\Omega\delta$。与点态上界合并，两个连续函数积分差为零，故在整个开域相等并延拓至闭域。这样任何发散的 $p$ 序列都可提取到同一一致极限 $\delta$ 的子列；若整个族不一致收敛，取与 $\delta$ 距离始终大于某正数的序列便产生矛盾。因此全族一致收敛，积分极限随之成立。证毕。

在球上 $(48.10)$ 中 $q\to1$、$d^{-1/(p-1)}\to1$，因此直接有 $v_p(r)\to R-r$；(49.5) 也给 $T_p(B_R)\to\omega_d R^{d+1}/(d+1)$，正是 $\int_{B_R}(R-r)\,dx$。这与一般变分证明相互核对。与上一节不同，这里不需要对 $T_p$ 再取幂，解本身和积分就有有限精确极限。

## 习题

<div data-mb-exercise="ch49-ex01">

**练习 49.1。** 在二维 $p=3$、半径为二的球上求 $T_p$ 及单位载荷的最大高度，然后写出 (49.8) 给第一 $p$-特征值的双边界。

</div>

<div data-mb-exercise="ch49-ex02">

**练习 49.2。** 证明 $\lambda_{1,p}$ 在 $\Omega_\rho=\rho\Omega$ 中按 $\rho^{-p}$ 缩放，再用 (49.4) 证明无量纲量 $\lambda_{1,p}T_p^{p-1}/V^{p-1}$ 不随整体缩放改变。

</div>

<div data-mb-exercise="ch49-ex03">

**练习 49.3。** 对任意有界光滑域，利用 (49.9) 的等周估计给 $h(\Omega)$ 的同体积球下界，并说明 (49.10) 的极限为何与之相容。

</div>

<div data-mb-exercise="ch49-ex04">

**练习 49.4。** 用 $p$-扭转变分最大化式取距离函数 $\delta$ 为测试，证明对任意 $p>1$ 有
$T_p\ge[p\int_\Omega\delta-V]/(p-1)$。再说明为什么这个界在小 $p$ 时可能无用但在 $p\to\infty$ 时提供了关键下界。

</div>

<div data-mb-exercise="ch49-ex05">

**练习 49.5。** 在 $d$ 维半径 $R$ 的球上，分别从定义直接计算 $\int\delta$ 和 Cheeger 常数，并核对两个端点极限 (49.10)、(49.11) 的值。

</div>

[查看本章题解](SOLUTIONS.md#第四十九章)
