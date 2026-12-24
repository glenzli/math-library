# 第二十二章　向量 play 与 stop：支撑函数耗散和球形约束下的直线加载

上一章的标量模型中，一个点只能贴着区间左端或右端运动，故耗散恰是阈值乘滑移总变差。如果输入变成多维路径，允许的相对位移集合可以是一只凸多面体或一只球。此时运动速度沿外法向，而状态沿边界还可以逐渐转向，不能把每个方向的变化都看成互不相关的标量截断。本章先把一般凸集的储能与耗散分开，再求出球形约束响应直线输入的连续时间解析轨迹。

## 22.1　从平移的可行集变回固定凸集

取有限维欧氏空间 $\mathbb R^d$，固定非空紧凸集 $K$，假设 $0\in K$。输入 $u:[0,T]\to\mathbb R^d$ 为 Lipschitz 路径。给定初始 stop 状态 $z_0\in K$，令 play 状态为 $y=u-z$，故 $y(0)=u(0)-z_0$。

令第二十章的移动集 $C(t)=u(t)-K$。其 Hausdorff 距离满足 $d_H(C(t),C(s))\le\|u(t)-u(s)\|$（使用同一 $K$ 元素平移配对），所以第二十章存在唯一性定理适用。

**定义 22.1（向量 stop 与 play）。** 定义 $y(t)$ 为上述移动集的扫掠过程，即
$$
 y(t)\in C(t),\qquad -\dot y(t)\in N_{C(t)}(y(t)).
$$
定义 $z(t)=u(t)-y(t)$ 为 stop。平移加反射的法向锥满足 $N_{u-K}(u-z)=-N_K(z)$，故等价问题为
$$
 z(t)\in K,\quad z(0)=z_0,\qquad
 \dot z(t)+\eta(t)=\dot u(t),\quad
         \eta(t)\in N_K(z(t)),
 \qquad \eta=\dot y .
 \tag{22.1}
$$
所有微分条件均在几乎处处的意义下成立，$y,z$ 为绝对连续路径。法向变换式可以直接核对：对于任意 $w\in K$，移动可行集中的测试点为 $u-w$，其差 $(u-w)-(u-z)=-(w-z)$，故法向定义恰有相反符号。

这使得标量 stop 的夹在区间内的状态约束推广至任意凸集。相关向量 play 的数学分析可参看 Recupero 的研究 [BV-norm continuity of sweeping processes driven by a set with constant shape](https://doi.org/10.1016/j.jde.2016.08.025)。本章只用上一章已获的有限维 Lipschitz 输入存在唯一性，不使用更一般的有界变差路径定理。

## 22.2　滑移与 stop 的速度分解互相垂直

**命题 22.2（正交分解与输入稳定性）。** 对 (22.1) 的解，几乎处处
$$
 \langle\dot z,\eta\rangle=0,\qquad
       \|\dot u\|^2=\|\dot z\|^2+\|\eta\|^2 .
 \tag{22.2}
$$
对于从同一个凸集 $K$ 出发的两组输入与初值，设对应 stop 状态为 $z,\widetilde z$，则
$$
 \|z(t)-\widetilde z(t)\|
 \le\|z_0-\widetilde z_0\|
 +\int_0^t\|\dot u(s)-\dot{\widetilde u}(s)\|\,ds.
 \tag{22.3}
$$

**证明。** 在 $z$ 可微且 $\eta\in N_K(z)$ 的内时刻，任意很小的正负 $h$ 均有 $z(t+h)\in K$，故 $\langle\eta(t),z(t+h)-z(t)\rangle\le0$。分别用正、负 $h$ 去除并取极限，得到 $\langle\eta(t),\dot z(t)\rangle$ 同时不大于零、不小于零。结合 $\dot u=\dot z+\eta$ 展开平方即得 (22.2)。因此两种响应的速度范数均不超过输入速度，即使输入方向迅速变化也不会凭空增加速度。

另取两组解，记 $\widetilde\eta=\dot{\widetilde y}$。凸法向锥的定义给
$$
 \langle\eta-\widetilde\eta,z-\widetilde z\rangle\ge0,
$$
分别以另一状态为测试点可知 $\langle\eta,z-\widetilde z\rangle\ge0$、$\langle\widetilde\eta,z-\widetilde z\rangle\le0$。相减两个演化方程，取同状态差内积，得到
$$
 \tfrac12(\|z-\widetilde z\|^2)'
       \le\langle z-\widetilde z,\dot u-\dot{\widetilde u}\rangle .
$$
为避免在两状态恰相同时除以零，对 $\epsilon>0$ 计算 $(\|z-\widetilde z\|^2+\epsilon^2)^{1/2}$ 的导数，其值由上式至多为 $\|\dot u-\dot{\widetilde u}\|$。积分再令 $\epsilon\downarrow0$ 即得 (22.3)。

特别地，若两个输入只差一个常向量，而初始 stop 相同，则它们的 stop 路径完全相同，play 路径只差原常向量。这说明输入的平移与改变初始相对位置是两个不同的操作。

## 22.3　耗散不再必为固定阈值乘欧氏变差

设 $h_K$ 为凸集 $K$ 的支撑函数，
$$
 h_K(v)=\max_{w\in K}\langle w,v\rangle .
$$
有 $0\in K$ 使 $h_K(v)\ge0$，紧性保证其为有限连续函数。

**定理 22.3（向量功平衡）。** 对任意 $0\le t_0\le t_1\le T$，
$$
 \int_{t_0}^{t_1}\langle z,\dot u\rangle\,dt
  =\frac{\|z(t_1)\|^2-\|z(t_0)\|^2}{2}
    +\int_{t_0}^{t_1}h_K(\dot y)\,dt .
 \tag{22.4}
$$
特别地若 $K$ 为以原点为中心、半径 $r>0$ 的闭欧氏球，第二项恰等于 $r\operatorname{Var}_{[t_0,t_1]}(y)$。

**证明。** 正常锥条件 $\eta\in N_K(z)$ 等价于 $\langle\eta,w-z\rangle\le0$ 对全部 $w\in K$。所以当前 $z$ 恰实现该方向的支撑值，即 $\langle z,\eta\rangle=h_K(\eta)$。由 (22.1)，$\langle z,\dot u\rangle=\langle z,\dot z\rangle+\langle z,\eta\rangle$，积分后第一项由绝对连续平方范数的链式法则给储能差，第二项为支撑函数积分。球的支撑函数为 $r\|v\|$（Cauchy–Schwarz 加上沿 $v$ 的球面取等），且绝对连续曲线变差为 $\int\|\dot y\|$，故得特别式。

如果 $K=\prod_{j=1}^d[-r_j,r_j]$，则 $h_K(v)=\sum_j r_j|v_j|$，由法向锥的逐坐标积结构，(22.1) 的各坐标是上一章相应阈值的标量 stop。这与球形集合不同：球的法向通常不平行于某个固定坐标方向，分量之间有约束耦合，耗散不应改写成对各坐标变差分别乘半径再相加。

## 22.4　球形约束直线输入的接触与滑移

只考虑 $K=\{z:\|z\|\le r\}$，$r>0$。初态 $z_0$ 可在球内或球面，输入以常速度 $\dot u=v e$ 运动，其中 $v>0$ 且 $\|e\|=1$。将初态分解为
$$
 z_0=q_0 e+w_0,\quad w_0\perp e,\quad a=\|w_0\|\le r .
$$
沿直线移动时前方球面坐标为 $q_*=\sqrt{r^2-a^2}$。因 $z_0$ 在球内，$q_0\le q_*$，故定义接触时刻
$$
 t_*=(q_*-q_0)/v\ge0 .
$$

**定理 22.4（直线加载的显式 stop）。** 在 $0\le t\le t_*$，$z(t)=z_0+vte$。若 $a=0$，从 $t_*$ 开始 $z(t)=re$ 恒定。若 $a>0$，记 $f=w_0/a$、$s_*=q_*/r\in[0,1)$，则从 $t_*$ 开始有
$$
 \begin{aligned}
 \xi(t)&=\operatorname{artanh}(s_*)+\frac v r(t-t_*),\\
 s(t)&=\tanh\xi(t),\\
 z(t)&=r\bigl(s(t)e+\operatorname{sech}\xi(t)\,f\bigr),
          \qquad \operatorname{sech}\xi=1/\cosh\xi .
 \end{aligned}
 \tag{22.5}
$$
此时 $\dot y=v s(t)\,z(t)/r$；滑移部分的耗散积分
$$
 \int_{t_*}^{t}r\|\dot y\|\,d\tau
  =r^2\bigl(\log\cosh\xi(t)-\log\cosh\xi(t_*)\bigr)
 \tag{22.6}
$$
在 $a=0$ 情形改为 $r v(t-t_*)$。公式只在给定输入时间范围内取其相应的限制。

**证明。** 在接触前，直线段始终在球内：其平方范数是 $(q_0+vt)^2+a^2$，$|q_0+vt|\le q_*$。令 $\dot z=ve$，$\eta=0$，满足法向条件（零向量在任意点的法向锥中）。这包括初始在后方球面而随后严格进入球内的情况。

在球面上，法向锥为 $\{\gamma z/r:\gamma\ge0\}$。这是由支撑函数 $\max_{\|w\|\le r}v^\mathsf T w=r\|v\|$ 的取等条件直接得到；在球内部法向锥只有零。若 $a=0$，接触时 $z=re$，此后令 $\dot z=0$、$\eta=ve$，确为该外法向，满足全部条件。

若 $a>0$，令 $n=s e+\sqrt{1-s^2}f$，$z=r n$。从接触处 $n$ 在 $e,f$ 所张成平面内，且 $s=s_*\ge0$。沿 (22.1) 的正交分解，应取外法向滑移 $\eta=(ve\cdot n)n=v s n$，于是切向速度 $\dot z=v(e-s n)$，在 $e$ 方向给
$$
 \dot s=(v/r)(1-s^2).
$$
取满足初值的 $\xi$ 后，$s=\tanh\xi$ 的导数恰为此式。由于 $\sqrt{1-s^2}=\operatorname{sech}\xi>0$，对 (22.5) 微分后可独立核对其在 $f$ 方向的导数为 $-v s\sqrt{1-s^2}$；这正是 $v(e-sn)$ 的 $f$ 分量。因此 (22.5) 确满足整个向量方程，接触时也与直线段的端点相符。现有 $s(t)\ge0$，故滑移外法向的系数非负。将两段相接，得到合法绝对连续解；由第二十章存在唯一性，它就是所求解。

耗散在接触前为零；接触后 $r\|\dot y\|=rvs(t)$。当 $a>0$，由 $\xi'=v/r$ 和 $(\log\cosh\xi)'=\tanh\xi$（对 $\xi$ 求导）积分得到 (22.6)。当 $a=0$，滑移速度恒为 $v$，直接得线性耗散。这描述的是球面上朝向输入方向的逐渐调整，非一接触就将 stop 强行置于正前方的球面点。

## 习题

<div data-mb-exercise="ch22-ex01">

设盒约束 $K=[-1,1]\times[-2,2]$，$z_0=0$，输入从零出发沿直线 $u(t)=(3t,4t)$，$0\le t\le1$。求 $z(1),y(1)$ 及总耗散，分别检查两坐标的接触时刻。

</div>

<div data-mb-exercise="ch22-ex02">

给定同一凸集 $K$、同一 stop 初始值，两组输入差为常向量 $c$。用 (22.3) 证明 stop 路径相同，并判断两组 play 路径之间的关系。两组的总耗散是否相同？

</div>

<div data-mb-exercise="ch22-ex03">

球半径 $r=2$，初态 $z_0=(-1,1)$，输入速度为 $(1,0)$。求两阶段分界时刻、接触点以及接触瞬间 $\dot y$ 的右极限。

</div>

<div data-mb-exercise="ch22-ex04">

单位圆盘、初态 $z_0=(0,1)$，输入 $u(t)=(t,0)$。求 $t=\log3$ 时的 stop 向量及从零时刻到该时刻的耗散。

</div>

<div data-mb-exercise="ch22-ex05">

仍取上一题单位圆盘实例，在 $t=1$ 时比较连续 stop 状态与仅使用一次追赶投影（整个 $[0,1]$ 为一步）的状态，说明沿直线输入也不总能只用单次终点投影求出向量 stop 的真值。

</div>

[查看习题解答](SOLUTIONS.md#第二十二章)
