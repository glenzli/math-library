# 第四章　只改一小段动作，终点的变化从哪里来

连续一秒都踩同一个踏板，和只改动其中极短的一段，试验的成本很不一样。短段上的动作可以整个换掉，随后仍使用原来的控制。替换造成的位置差会继续传到终点，所以比较替换前后的即时运行成本还不够。沿原轨迹从终点倒解一条线性方程，可以把后面所有这类影响折算到发生改动的那个时刻。

## 4.1 终点读数怎样沿原轨迹倒传

在[第一章](01_controlled_trajectories_and_dynamic_programming.md)的模型中，再假定 $f,\ell$ 对状态变量为 $C^1$，且它们的状态导数 $D_xf,D_x\ell$ 关于 $(s,x,a)$ 联合连续，$g$ 为 $C^1$。动作集仍可不凸。固定 $0\leq t<T$、初态 $x$ 及一个可行控制 $a^*$，记 $X^*=X^{a^*}_{t,x}$，并令

$$
A(s)=D_xf(s,X^*(s),a^*(s))\in\mathbb R^{d\times d},\qquad
b(s)=D_x\ell(s,X^*(s),a^*(s))\in\mathbb R^d .
$$

标量函数的梯度取列向量。$A,b$ 可测，范数分别由状态 Lipschitz 常数 $L_f,L_\ell$ 控制。

**定义 4.1（伴随与沿轨迹的局部比较量）。** 伴随是满足下列终值问题的绝对连续函数 $p:[t,T]\to\mathbb R^d$，方程按几乎处处理解。

$$
-p'(s)=A(s)^{\mathsf T}p(s)+b(s),\qquad
p(T)=Dg(X^*(T)).
$$

它存在且唯一。为看清这点，写 $p_T=Dg(X^*(T))$，从常值 $p_0=p_T$ 出发迭代 $p_{n+1}(s)=p_T+\int_s^T (A(q)^{\mathsf T}p_n(q)+b(q))\,dq$。第一次差至多 $C(T-s)$，其中 $C=L_f\|p_T\|+L_\ell$。随后相邻两次差的上界为 $CL_f^{n-1}(T-s)^n/n!$，$n\geq1$，因为每增加一次迭代就在已有上界上乘 $L_f$ 再从 $s$ 积到 $T$。这些界可求和，故有一致极限，且对积分换入极限的误差由 $L_f$ 乘一致误差控制。两个解之差的范数至多 $L_f$ 乘其从 $s$ 到 $T$ 的积分。迭代这一估计，得到原最大范数乘 $L_f^n(T-s)^n/n!$，趋于零，故解唯一。

对 $s\in[t,T]$、$y,w\in\mathbb R^d$、$v\in U$，定义

$$
\mathcal P(s,y,w,v)=w\cdot f(s,y,v)+\ell(s,y,v).
$$

沿原轨迹取 $w=p(s)$ 时，第一项把瞬时速度变化换算成由出发点传往未来的成本变化。第二章的 Hamilton 函数满足 $H(s,y,w)=-\min_{v\in U}\mathcal P(s,y,w,v)$。

## 4.2 换掉一个短动作的成本差

固定 $\theta\in(t,T)$ 和 $v\in U$。给 $0<h<T-\theta$，用动作 $v$ 替换 $a^*$ 在 $I_h=[\theta,\theta+h)$ 的取值，其余时刻照旧，得到可行控制 $a_h$。记 $X_h=X^{a_h}_{t,x}$、$z_h=X_h-X^*$。

**命题 4.2（针刺替换的成本展开）。** 在上述假设下，当 $h\downarrow0$ 时，

$$
J(t,x;a_h)-J(t,x;a^*)=
\int_{\theta}^{\theta+h}
\bigl[\mathcal P(s,X^*(s),p(s),v)
-\mathcal P(s,X^*(s),p(s),a^*(s))\bigr]\,ds+o(h).
$$

**证明。** 两条轨迹的状态差由同动作下的 Lipschitz 界和替换区间内的速度差控制。对任意 $s$，

$$
\|z_h(s)\|\leq 2M_f h+L_f\int_t^s\|z_h(q)\|\,dq .
$$

像命题 1.2 那样反复代回积分，得到 $\|z_h\|_\infty\leq C_X h$，其中 $C_X=2M_f e^{L_f(T-t)}$。令

$$
B_f(s)=f(s,X^*(s),v)-f(s,X^*(s),a^*(s)),\qquad
B_\ell(s)=\ell(s,X^*(s),v)-\ell(s,X^*(s),a^*(s)).
$$

把状态方程与运行成本的差写成

$$
\begin{aligned}
z_h'&=A z_h+\mathbf1_{I_h}B_f+r_f,\\
\ell(s,X_h(s),a_h(s))-\ell(s,X^*(s),a^*(s))
&=b(s)\cdot z_h(s)+\mathbf1_{I_h}(s)B_\ell(s)+r_\ell(s).
\end{aligned}
$$

在 $I_h$ 外，动作相同，状态 Taylor 展开给余项界 $C_Xh\,\omega(C_Xh)$，其中 $\omega$ 可取为两个状态导数在共同紧集上的一致连续模之和。这里的紧集由时间带、轨迹所在的闭球与紧动作集相乘得到。在 $I_h$ 内，已经单独取出 $B_f,B_\ell$，剩余的状态变化及被减掉的线性项分别给 $\|r_f(s)\|\leq2L_f\|z_h(s)\|$、$|r_\ell(s)|\leq2L_\ell\|z_h(s)\|$。由于此区间长 $h$，两个余项在全程的 $L^1$ 范数均为 $o(h)$。

沿轨迹使用绝对连续函数的乘积法则和伴随方程。由于 $z_h(t)=0$，

$$
\begin{aligned}
p(T)\cdot z_h(T)+\int_t^T b(s)\cdot z_h(s)\,ds
&=\int_t^T p(s)\cdot\bigl(z_h'(s)-A(s)z_h(s)\bigr)\,ds\\
&=\int_{I_h}p(s)\cdot B_f(s)\,ds+o(h).
\end{aligned}
$$

最后 $g(X_h(T))-g(X^*(T))=p(T)\cdot z_h(T)+o(h)$，因为 $g$ 可微且 $\|z_h\|_\infty=O(h)$。将三式代回总成本差，线性的状态差全部消去，只剩 $\int_{I_h}(p\cdot B_f+B_\ell)$ 加 $o(h)$，即所求展开。

## 4.3 让所有替代动作逐一通过检验

**定理 4.3（固定时域、自由终态的 Pontryagin 最小原理）。** 在本章假设下，若第一章的极小问题从 $(t,x)$ 出发有最优控制 $a^*$，则其伴随 $p$ 满足对几乎所有 $s\in(t,T)$，

$$
\mathcal P(s,X^*(s),p(s),a^*(s))
=\min_{v\in U}\mathcal P(s,X^*(s),p(s),v).
$$

**证明。** 定义 $q(s)=\mathcal P(s,X^*(s),p(s),a^*(s))$。它有界可测。函数 $Q(\theta)=\int_t^\theta q(s)\,ds$ 绝对连续，由微积分基本定理，几乎处处 $Q'(\theta)=q(\theta)$。固定这样一个 $\theta$。对任意 $v\in U$，最优性的定义给 $J(t,x;a_h)-J(t,x;a^*)\geq0$。将命题 4.2 的展开除以 $h$。左边的非负性保留，而 $h^{-1}\int_\theta^{\theta+h}q(s)\,ds$ 趋于 $q(\theta)$。固定 $v$ 时，$s\mapsto\mathcal P(s,X^*(s),p(s),v)$ 连续，所以它的平均趋于 $\mathcal P(\theta,X^*(\theta),p(\theta),v)$。于是这个值至少为 $q(\theta)$。可用的时刻只由 $Q$ 的微积分基本定理结论决定，对所有 $v$ 是同一个全测集。再用 $a^*(\theta)\in U$ 取得等号。

这个版本的终态由控制选择，没有额外终态约束，所以伴随终值正是终端成本的梯度。在用 $-\mathcal P$ 表示 Hamilton 函数的约定中，同一个结论写作最大化条件。

## 4.4 最优行程中的一次换向

取 $T=1$、$x(0)=0$、$x'=a$、$U=[-1,1]$ 及 $\ell=(2s-2)a$。令

$$
\sigma(z)=\int_0^z\min\{1,(2-|q|)_+\}\,dq,\qquad g(z)=\sigma(z).
$$

$\sigma$ 有界且为 $C^1$，在 $[-1,1]$ 上等于 $z$。因为 $\lvert X(1)\rvert\leq1$，故对任何控制 $p(1)=1$。动力学与运行成本不依赖状态，所以伴随 $p$ 恒为 $1$。定理的局部比较量因此是 $(2s-1)a$。在前半段应取 $a=1$，在后半段应取 $a=-1$，中间切换时刻的动作不影响积分。

这个例子也能直接证明该选择确实最优。所有终态都在 $\sigma(z)=z$ 的范围内，所以 $J=\int_0^1(2s-1)a(s)\,ds$。逐点最小成本是 $-|2s-1|$，上述控制实现其积分 $-1/2$。相应的轨迹先达到 $1/2$，随后返回 $0$。

必要条件有时也会留下非最优行程。取 $T=1,x(0)=0$、同一动作集和动力学，令 $\ell=0$、$g(z)=-z^2/(1+z^2)$。对控制 $a^*=0$，终态与伴随均为 $0$，故每个动作都最小化沿轨迹的 $\mathcal P$。但此控制成本为零，常值控制 $a=1$ 的成本为 $-1/2$。验证定理中的零剩余量是沿一条轨迹达到全局下界的条件，此处的伴随只记录该候选轨迹的一阶代价。

## 习题

<div data-mb-exercise="det-opt-04-01">

**4.1** 假定命题 4.2 中 $D_xf,D_x\ell$ 对状态一致 Lipschitz，且 $Dg$ 也 Lipschitz。证明针刺替换成本展开的 $o(h)$ 可以加强为 $O(h^2)$。

</div>

<div data-mb-exercise="det-opt-04-02">

**4.2** 在第 4.4 节第一个模型中将 $g$ 换成 $\lambda\sigma$，其中 $\lambda\geq0$。求最优控制与成本，说明 $\lambda=0$ 和 $\lambda=2$ 时怎样处理换向点。

</div>

<div data-mb-exercise="det-opt-04-03">

**4.3** 令 $U=[-1,1]$、$\ell=0$、$g(z)=\arctan z$，动力学改为 $x'=a/(1+x^2)$。设 $\Phi(x)=x+x^3/3$。写出任意控制的 $\Phi(X(s))$，求最优终态与成本，并用 $\Phi'(X(s))$ 表示与任意控制对应的伴随。

</div>

<div data-mb-exercise="det-opt-04-04">

**4.4** 令 $T=\pi$、$x(0)=0$、$x'=a$、$U=[-1,1]$、$\ell=0$、$g(z)=\cos z$。验证常值控制 $a=0$ 与 $a=1$ 均满足定理 4.3 的伴随最小条件，比较两者成本并找出可行的最小成本。

</div>

<div data-mb-exercise="det-opt-04-05">

**4.5** 对给定可行控制 $a^*$ 及其伴随 $p$，记 $K=\{y\in\mathbb R^d:\|y-x\|\leq M_f(T-t)\}$。设 $g(y)-g(X^*(T))\geq p(T)\cdot(y-X^*(T))$ 对 $y\in K$ 成立，并且对几乎所有 $s$ 同时对任意 $y\in K,v\in U$ 有

$$
\mathcal P(s,y,p(s),v)-\mathcal P(s,X^*(s),p(s),a^*(s))
\geq D_x\mathcal P(s,X^*(s),p(s),a^*(s))\cdot(y-X^*(s)).
$$

证明 $a^*$ 为全局最优控制。

</div>
