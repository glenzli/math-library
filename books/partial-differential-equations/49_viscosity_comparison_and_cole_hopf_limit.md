# 第四十九章　到了没有梯度的折角，方程该怎么检验

在 Hopf–Lax 演化里，代价最小的出发点可能不止一个，折角处就没有单一梯度。这里不能简单宣布方程失效，也不宜选一个方向导数硬填进去。可以改用从上方或下方贴住解的光滑曲面：只在接触点比较它的导数，并用两种相反的不等式保留演化规则。这种检验不仅识别出上章的公式，还能区分看似同样符合经典方程的非光滑候选。

## 49.1 上面贴出什么，下面贴出什么

考虑
$$
                    u_t+\tfrac12|\nabla u|^2=0 .
 \tag{49.1}
$$
连续函数 $u$ 叫黏性次解，若任意 $C^1$ 测试函数 $\phi$ 在内部时空点从上方接触它，便有 $\phi_t+\tfrac12|\nabla\phi|^2\le0$；黏性上解用从下方接触的测试函数，要求不等式 $\ge0$。接触是局部的，允许先给 $\phi$ 加常数，使接触点两值相等。两者兼有即为黏性解。对经典可微解，接触自动让一阶导数吻合，因此两种定义相容。

**命题 49.1（Hopf–Lax 是黏性解）。** 若 $f$ 全局 Lipschitz，则上一章的 $u(t,x)=Q_tf(x)$ 满足 (49.1) 的黏性条件，且 $u(t,\cdot)\to f$ 一致。

**证明。** 在接触点 $(t,x)$、$t>0$，由半群，
$$
       u(t,x)=\inf_v\left(u(t-h,x-hv)+h|v|^2/2\right)
                           \qquad(0<h<t).
 \tag{49.2}
$$
若 $\phi$ 从上方接触，取任意固定 $v$。对足够小的 $h$，候选 $(t-h,x-hv)$ 在接触邻域内。于是 $\phi(t,x)\le\phi(t-h,x-hv)+h|v|^2/2$，除以 $h$ 取极限给 $\phi_t+v\cdot\nabla\phi\le|v|^2/2$。让 $v$ 任意，利用 $\sup_v(v\cdot p-|v|^2/2)=|p|^2/2$ 即得次解条件。

若 $\phi$ 从下方接触，选 (49.2) 的一个最优 $v_h$。上一章的搜索半径应用于 $Q_{t-h}f$，其空间 Lipschitz 常数不超过 $L$，给 $|v_h|\le L$。因而同样可用接触邻域，现在 $\phi(t,x)\ge\phi(t-h,x-hv_h)+h|v_h|^2/2$。抽取 $v_h\to v$ 的子列，取极限得 $\phi_t+v\cdot\nabla\phi\ge|v|^2/2$。由于 $|\nabla\phi|^2/2$ 不小于 $v\cdot\nabla\phi-|v|^2/2$，得到上解条件。回到初值的一致误差由 (48.2) 已知。$\square$

## 49.2 比较原理：两个测试点靠近，但不能重叠使用同一个导数

**定理 49.2（全空间的有界 Lipschitz 比较）。** 若 $u$ 为次解、$v$ 为上解，两者在 $[0,T]\times\mathbb R^n$ 有界、一致连续，且关于空间一致 $L$-Lipschitz，并有 $u(0,\cdot)\le v(0,\cdot)$，则 $u\le v$。

**证明。** 若某处有正差，由连续性可取正差时刻 $0<t_0<T'<T$，位置为 $x_0$。先固定足够小的 $\eta>0$，再取足够小的 $\alpha>0$，用下式作最大化（$t,s\in[0,T')$）：
$$
 u(t,x)-v(s,y)-\frac{|x-y|^2+|t-s|^2}{2\varepsilon}
       -\alpha(\langle x\rangle+\langle y\rangle)
                     -\frac{\eta}{T'-t}-\frac{\eta}{T'-s},
       \qquad \langle x\rangle=(1+|x|^2)^{1/2}.
$$
取相同的时空点 $(t_0,x_0)$ 两次，最大值有一个与 $\varepsilon$ 无关的严格正下界。空间惩罚与终时屏障使最大值实际取到；有界性又让极大点满足 $|x-y|+|t-s|=O(\sqrt{\varepsilon})$。若 $t=0$，初始序关系与 $v$ 的一致连续性给 $u(0,x)-v(s,y)\le v(0,x)-v(s,y)\to0$；若 $s=0$，对 $u$ 同理。两种都与正下界矛盾，故小 $\varepsilon$ 时接触点均在内部。

固定 $(s,y)$ 看 $u$，再固定 $(t,x)$ 看 $v$，所得空间测试梯度和时间导数为
$$
\begin{aligned}
 p_u&=(x-y)/\varepsilon+\alpha\nabla\langle x\rangle,
 &q_u&=(t-s)/\varepsilon+\eta/(T'-t)^2,\\
 p_v&=(x-y)/\varepsilon-\alpha\nabla\langle y\rangle,
 &q_v&=(t-s)/\varepsilon-\eta/(T'-s)^2 .
\end{aligned}
$$
在上接触或下接触处，空间测试梯度范数均不超过 $L$：对空间中任一方向用一侧差商和被接触函数的 Lipschitz 界，再用反方向，便可控制全部方向分量。由 $q_u+H(p_u)\le0$、$q_v+H(p_v)\ge0$ 得
$$
 \frac{2\eta}{(T')^2}
 \le q_u-q_v
 \le H(p_v)-H(p_u)
 \le L|p_v-p_u|
 \le 2L\alpha .
$$
先选 $\eta$ 后可将 $\alpha$ 取得足够小，使其矛盾。最后由连续性包含 $t=T$ 的结论。$\square$

这个范围已覆盖有界 Lipschitz 初值所生成的 Hopf–Lax 解：定理 48.2 给所需空间和时间一致连续性。比较原理因此给它在这个类中的唯一性，也给在粗糙初值下验证「正确折角」的方法。更一般的比较理论可见 [Crandall–Lions 的原始论文](https://doi.org/10.2307/1999343)。

## 49.3 小黏性正好把最小值变成指数积分

考虑 $\nu>0$ 的黏性方程 $u_t+\tfrac12|\nabla u|^2=\nu\Delta u$，令 $w=\exp(-u/(2\nu))$。链式法则给 $w_t=\nu\Delta w$，前者的二次项与拉普拉斯链式法则产生的二次项正好抵消。因此对有界 Lipschitz 的初值 $f$，从热核得到
$$
 u^\nu(t,x)=-2\nu\log\left[
 (4\pi\nu t)^{-n/2}\int_{\mathbb R^n}
       \exp\left(-\frac{f(y)+|x-y|^2/(2t)}{2\nu}\right)dy
             \right] .
 \tag{49.3}
$$
这个变换称为 Cole–Hopf 变换。热方程读出一个加权平均；取负对数并令黏性消失时，该平均主要由接近最低代价的候选点决定。

**命题 49.3（消失黏性与一致的 Laplace 估计）。** 对 $0<t_0<T$，存在常数 $C$ 只依赖 $t_0,T,n,\|f\|_\infty,L$，使 $0<\nu\le1$ 时
$$
 \sup_{t_0\le t\le T,\ x\in\mathbb R^n}|u^\nu(t,x)-Q_t f(x)|
                               \le C\nu(1+|\log\nu|).
 \tag{49.4}
$$

**证明。** 记 $F(y)=f(y)+|x-y|^2/(2t)$，$m=\min_y F(y)$，并让 $I$ 表示 (49.3) 中把 $F$ 改成 $F-m$ 后的归一化积分。设 $A=\|f\|_\infty$。因 $m\le f(x)\le A$，有 $F-m\ge |x-y|^2/(2t)-2A$。若 $|x-y|^2\ge 8At$，便至少为 $|x-y|^2/(4t)$。因此在半径 $\sqrt{8AT}+1$ 的球上以一作指数上界，球外用更宽的高斯积分，得到 $I\le C_1\nu^{-n/2}$，常数独立于 $x,t$。反过来，若 $y_*$ 最优，由 $|x-y_*|\le Lt$，
$$
          F(y_*+z)-m\le 2L|z|+\frac{|z|^2}{2t}.
$$
在 $|z|\le\nu$ 上，除以 $2\nu$ 不超过 $L+1/(4t_0)$。贡献至少是一个正维数常数乘 $\nu^n$，再乘高斯归一化因子，得 $I\ge C_2\nu^{n/2}$。取对数并用 $u^\nu-m=-2\nu\log I$，得到 (49.4)。$\square$

这份估计不要求为最优出发点作二阶非退化假设，也不要求最优点唯一。若还要包含 $t=0$，可用一段独立的初值估计。令 $Z$ 为标准 $n$ 维正态向量，将热核平均换成对 $x+\sqrt{2\nu t}Z$ 的期望。Jensen 不等式给 $u^\nu(t,x)-f(x)\le L\sqrt{2n\nu t}$；在另一侧，用 $|Z|\le\sum_i|Z_i|$ 并对每一维配方，得 $\mathbb E e^{b|Z|}\le 2^n e^{nb^2/2}$ 对 $b\ge0$ 成立。代取 $b=L\sqrt{t/(2\nu)}$，便有
$$
  u^\nu(t,x)-f(x)\ge -2\nu n\log2-nL^2 t/2.
$$
联合 (48.2)，可把短时间内的差异统一压小；然后对其余时间使用 (49.4)，即得整个 $[0,T]$ 上的一致收敛。这里 (49.4) 的速率本身仍只用于离开零时刻的区间。

## 习题

<div data-mb-exercise="ch49-ex01">

**49.1** 对 $u(t,x)=-|x|-t/2$，在 $x=0$ 分析上、下接触测试函数的空间斜率和时间导数，直接核对黏性条件。

</div>

<div data-mb-exercise="ch49-ex02">

**49.2** 代入上一章求得的 $Q_t|\cdot|(x)$，检查 $|x|=t$ 两侧的一阶导数是否匹配，并验证 $t>0$ 时它在整个实线上是 (49.1) 的经典 $C^1$ 解。

</div>

<div data-mb-exercise="ch49-ex03">

**49.3** 若两份有界 Lipschitz 初值差的上确界不超过 $\varepsilon$，用比较原理和常数平移说明对应的黏性解始终相差不超过 $\varepsilon$。哪里用到了方程不直接依赖解的取值？

</div>

<div data-mb-exercise="ch49-ex04">

**49.4** 对一维 $f(y)=-|y|$，尽管它无界，(49.3) 仍有限。令 $\Phi$ 为标准正态分布的累积分布函数，计算 $x=0$ 的精确 $u^\nu(t,0)$，并与 $Q_tf(0)$ 比较。

</div>

<div data-mb-exercise="ch49-ex05">

**49.5** 在有界 Lipschitz 初值下，只用 (49.3) 证明每个 $\nu>0$、$t>0$ 的 $u^\nu(t,\cdot)$ 都不增大初值的空间 Lipschitz 常数，同时保持初值序关系。

</div>

[本章习题解答](SOLUTIONS.md#第四十九章)
