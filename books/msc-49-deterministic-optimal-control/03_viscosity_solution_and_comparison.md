# 第三章　在值函数的折角上怎样检验方程

在速度受限的小车上，再前进一点能否降低最终误差，取决于当前位置是否还来得及驶到原点。恰好来得及的边界把值函数的零平段和一条斜坡接在一起，边界上没有空间导数。动态规划仍能比较原地的成本与一小段之后的成本。若以一张光滑曲面贴住值函数，这种比较就能限制曲面的斜率，再用这些限制辨认哪些折角符合控制问题。

## 3.1 用贴住值函数的曲面读出不等式

沿用[第一章](01_controlled_trajectories_and_dynamic_programming.md)的模型及[第二章](02_hjb_equation_and_feedback_verification.md)的 Hamilton 函数 $H$。设 $u:[0,T]\times\mathbb R^d\to\mathbb R$ 连续。测试函数 $\phi$ 只须在待检验点的开邻域为 $C^1$。

**定义 3.1（终值 HJB 的黏性不等式）。** 若每个内点 $(t,x)\in(0,T)\times\mathbb R^d$ 及每个使 $u-\phi$ 在此点取局部极大值的 $\phi$ 都满足

$$
-\phi_t(t,x)+H(t,x,D_x\phi(t,x))\leq0,
$$

则称 $u$ 为黏性次解。若将局部极大改成局部极小、将不等式改成 $\geq0$，则称 $u$ 为黏性上解。黏性解同时满足两类条件。终值 $u(T,\cdot)=g$ 依连续函数的普通逐点等式理解。

**定理 3.2（动态规划给出黏性解）。** 在第一章的假设下，值函数 $V$ 是终值 HJB 的黏性解。

**证明。** 固定测试内点 $(t,x)$，加常数使 $\phi(t,x)=V(t,x)$。取 $\tau>0$ 充分小，则所有从 $(t,x)$ 出发的短轨迹在 $[t,t+\tau]$ 都落在比较邻域内，因为位移不超过 $M_f\tau$。对任何短段控制 $a$，以 $X=X^a_{t,x}$ 记其轨迹，并定义

$$
B_\tau(a)=\int_t^{t+\tau}\ell(s,X(s),a(s))\,ds+\phi(t+\tau,X(t+\tau))-\phi(t,x).
$$

对 $b\in U$ 令 $Q(b)=\phi_t(t,x)+D_x\phi(t,x)\cdot f(t,x,b)+\ell(t,x,b)$。沿绝对连续轨迹积分 $\phi$ 的导数，并把被积函数中的 $(s,X(s))$ 换成 $(t,x)$，得到

$$
\left|B_\tau(a)-\int_t^{t+\tau}Q(a(s))\,ds\right|\leq \tau\omega(\tau),\qquad
\lim_{\tau\downarrow0}\omega(\tau)=0.
$$

误差对控制一致，因为 $(s,X(s))$ 与 $(t,x)$ 的距离一致趋于零，三个连续量 $\phi_t,D_x\phi\cdot f,\ell$ 在相应紧邻域与 $U$ 的乘积上一致连续。

若 $V-\phi$ 取局部极大，邻域内 $V\leq\phi$。动态规划给出对每段控制都成立的 $V(t,x)\leq\int_t^{t+\tau}\ell\,ds+V(t+\tau,X(t+\tau))$，故 $B_\tau(a)\geq0$。取任一常值动作 $b$，除以 $\tau$ 再令 $\tau$ 趋于零，得到 $Q(b)\geq0$。所以 $\min_U Q\geq0$，也就是次解不等式。

若 $V-\phi$ 取局部极小，邻域内 $V\geq\phi$。在动态规划式中取误差不超过 $\tau^2$ 的近优短段 $a_\tau$。于是 $B_\tau(a_\tau)\leq\tau^2$，而由一致余项界有 $B_\tau(a_\tau)\geq\tau\min_U Q-\tau\omega(\tau)$。取极限得到 $\min_U Q\leq0$，即上解不等式。终值由成本定义得到。

## 3.2 两张有公共终值的表能否不同

局部不等式分别约束从上面和下面的斜率，需要一种办法把这两侧接起来。即使两张表从不以可微方式直接相交，也可以把比较点暂时拆成相邻的两点，用惩罚项让两点靠拢。

**定理 3.3（有界 Lipschitz 类中的比较）。** 在第一章的模型下，设 $u,v$ 是有界且全局 Lipschitz 的函数 $[0,T]\times\mathbb R^d\to\mathbb R$，分别是终值 HJB 的黏性次解和黏性上解。若 $u(T,\cdot)\leq v(T,\cdot)$，则 $u\leq v$。特别地，值函数是此函数类中具有终值 $g$ 的唯一黏性解。

**证明。** 将时间改为 $\tau=T-t$，记 $\widehat u(\tau,x)=u(T-\tau,x)$、$\widehat v(\tau,x)=v(T-\tau,x)$ 和 $\widehat H(\tau,x,p)=H(T-\tau,x,p)$。测试函数作同一换元后，一阶算式变为 $\phi_\tau+\widehat H(\tau,x,D_x\phi)$，初端排序为 $\widehat u(0,\cdot)\leq\widehat v(0,\cdot)$。由 $H$ 的定义及 $\|f\|\leq M_f$，

$$
|\widehat H(\tau,x,p)-\widehat H(\tau,x,q)|\leq M_f\|p-q\|.
$$

若排序在某处失败，由连续性可取见证点 $(\tau_0,x_0)$，其中 $0<\tau_0<S<T$，且差为 $d_0=\widehat u(\tau_0,x_0)-\widehat v(\tau_0,x_0)>0$。令 $\langle x\rangle=\sqrt{1+\|x\|^2}$。选择正数 $\eta,\kappa,\delta$ 使

$$
\eta\tau_0+\frac{2\kappa}{S-\tau_0}+2\delta\langle x_0\rangle<d_0/2,\qquad
2M_f\delta<\eta/2.
$$

先取小的 $\eta$，再取小的 $\kappa,\delta$ 即可。对 $\varepsilon>0$，在 $(\tau,\sigma,x,y)\in[0,S)^2\times(\mathbb R^d)^2$ 上考察

$$
\widehat u(\tau,x)-\widehat v(\sigma,y)
-\frac{(\tau-\sigma)^2+\|x-y\|^2}{2\varepsilon}
-\eta\tau-\frac{\kappa}{S-\tau}-\frac{\kappa}{S-\sigma}
-\delta(\langle x\rangle+\langle y\rangle).
$$

在两点均取见证点时此式超过 $d_0/2$。由于两函数有界，式中惩罚把超过 $d_0/2$ 的点限制在一个紧集内，尤其使两个时刻与 $S$ 保持正距离、使 $x,y$ 有界。因此最大值在某组 $(\tau_\varepsilon,\sigma_\varepsilon,x_\varepsilon,y_\varepsilon)$ 处取得。最大值为正且所有惩罚非负，给出

$$
|\tau_\varepsilon-\sigma_\varepsilon|+\|x_\varepsilon-y_\varepsilon\|\longrightarrow0
\quad\text{当 }\varepsilon\downarrow0.
$$

若其中一个时刻为零，另一个就趋近零。在这些点上，

$$
\widehat u(\tau_\varepsilon,x_\varepsilon)-\widehat v(\sigma_\varepsilon,y_\varepsilon)
\leq
|\widehat u(\tau_\varepsilon,x_\varepsilon)-\widehat u(0,x_\varepsilon)|
+|\widehat v(0,x_\varepsilon)-\widehat v(\sigma_\varepsilon,y_\varepsilon)|,
$$

由两函数的全局 Lipschitz 界，右侧趋于零，违背最大值下界。故充分小的 $\varepsilon$ 对应两个内点。

以下略去最大点下标。令 $p=(x-y)/\varepsilon$，$L$ 为 $\widehat u$ 对空间变量的 Lipschitz 常数。在最大式中只把 $x$ 改成 $y$，所得值不大于原值，因此

$$
\frac{\|x-y\|^2}{2\varepsilon}\leq
\widehat u(\tau,x)-\widehat u(\tau,y)+\delta(\langle y\rangle-\langle x\rangle)
\leq(L+\delta)\|x-y\|.
$$

故 $\|p\|\leq2(L+\delta)$，包括 $x=y$。固定 $(\sigma,y)$，惩罚项给 $\widehat u$ 在 $(\tau,x)$ 的上方测试，时间和空间导数为

$$
\frac{\tau-\sigma}{\varepsilon}+\eta+\frac{\kappa}{(S-\tau)^2},
\qquad p+\delta D_x\langle x\rangle.
$$

固定 $(\tau,x)$，将比较式解为 $\widehat v$ 的下方测试，其导数为

$$
\frac{\tau-\sigma}{\varepsilon}-\frac{\kappa}{(S-\sigma)^2},
\qquad p-\delta D_y\langle y\rangle.
$$

把两个测试代入各自的黏性不等式并相减，利用 $\|D_x\langle x\rangle\|\leq1$ 及 Hamilton 函数的梯度参数 Lipschitz 界，得到

$$
\begin{aligned}
\eta+\frac{\kappa}{(S-\tau)^2}+\frac{\kappa}{(S-\sigma)^2}
&\leq \widehat H(\sigma,y,p-\delta D_y\langle y\rangle)
       -\widehat H(\tau,x,p+\delta D_x\langle x\rangle)\\
&\leq 2M_f\delta+|\widehat H(\sigma,y,p)-\widehat H(\tau,x,p)|.
\end{aligned}
$$

参数 $\delta,\kappa$ 固定时，位置、时刻和 $p$ 均留在一个紧集。由 $\widehat H$ 连续及两个比较点的距离趋于零，右端第二项趋于零。这和 $2M_f\delta<\eta/2$ 矛盾。于是排序处处成立。推论 1.4 与定理 3.2 说明 $V$ 属于此比较类，对两组同终值黏性解交换角色应用比较即得唯一性。

## 3.3 几乎处处通过检验的另一张表

取第一章的小车 $x'=a$、$a\in[-1,1]$，剩余时长为 $\tau=T-t$，且 $\ell=0$、$g(x)=\min\{2,|x|\}$。真实的表是

$$
V(T-\tau,x)=\min\{2,(|x|-\tau)_+\}.
$$

如果忘记在能到达原点时把误差降到零便已足够，容易写成 $w(\tau,x)=\min\{2,|x|-\tau\}$。它也有初端数据 $w(0,x)=g(x)$。当 $x\neq0$ 且 $|x|-\tau<2$ 时，$w_\tau=-1$、$|w_x|=1$。当 $|x|-\tau>2$ 时，两个导数均为零。因此 $w_\tau+|w_x|=0$ 在时空中几乎处处成立。

对任意 $0<\tau_0<T$，$\phi(\tau,x)=-\tau$ 在 $(\tau_0,0)$ 从下方贴住 $w$。它给出 $\phi_\tau+|\phi_x|=-1<0$，违反黏性上解条件。这样一来，两张表都能通过在普通可微点上的方程检验，但只保留同时接受上下方测试的那张表。

## 习题

<div data-mb-exercise="det-opt-03-01">

**3.1** 在剩余时长变量中，取第 3.3 节的真实值函数。固定 $\tau_0\in(0,T)$，在 $(\tau_0,\tau_0)$ 处确定所有从下方贴合的一阶导数，证明没有光滑函数从上方贴合，并核验该点的黏性不等式。

</div>

<div data-mb-exercise="det-opt-03-02">

**3.2** 令 $f=b\in\mathbb R^d$ 为常向量，运行成本为连续函数 $k(s)$，与状态和动作无关。对任意有界 Lipschitz 终值 $g$，写出 $V$。沿直线 $(s,x+(s-t)b)$ 检验它的黏性方程，允许 $g$ 在终点处不可微。

</div>

<div data-mb-exercise="det-opt-03-03">

**3.3** 设有界全局 Lipschitz 候选函数 $W$ 的每个上方测试满足 $-\phi_t+H(t,x,D_x\phi)\leq\varepsilon$，每个下方测试满足 $-\phi_t+H(t,x,D_x\phi)\geq-\varepsilon$，其中 $\varepsilon\geq0$。若 $|W(T,x)-g(x)|\leq\delta$ 对所有 $x$ 成立，且 $\delta\geq0$，证明

$$
|W(t,x)-V(t,x)|\leq\delta+\varepsilon(T-t).
$$

</div>

<div data-mb-exercise="det-opt-03-04">

**3.4** 仍取 $x'=a$、$a\in[-1,1]$ 及 $g(z)=\min\{2,|z|\}$，但在每个时刻支付 $\ell=\lambda|a|$，其中 $\lambda\geq0$。先证明到任意可达终点 $z$ 的最小运行成本为 $\lambda|z-x|$，再对 $|x|\leq 2$ 求值函数。写出该模型的 Hamilton 函数。

</div>

<div data-mb-exercise="det-opt-03-05">

**3.5** 设动力学及运行成本都与时间无关。令 $\mathcal T_h$ 将有界 Lipschitz 终值 $g$ 变为时长 $h$ 的值函数 $x\mapsto V(0,x)$，并规定 $\mathcal T_0g=g$。证明 $\mathcal T_r\mathcal T_s=\mathcal T_{r+s}$、$\mathcal T_h$ 保持点态排序，以及 $\|\mathcal T_hg-\mathcal T_h\widetilde g\|_\infty\leq\|g-\widetilde g\|_\infty$。

</div>
