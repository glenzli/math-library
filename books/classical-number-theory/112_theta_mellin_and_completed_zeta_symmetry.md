# 第一百一十二章　把 theta 的换尺度放进积分：完成 zeta 函数的对称方程

第 107 章用周期 Bernoulli 余项证明了 zeta 函数的亚纯延拓，却没有解释在变换 $s\mapsto1-s$ 之后，它与原函数的关系。这里换一条路线：把高斯指数函数乘上适当的幂，在全部正实轴上积分，得到幂倒数和乘 Gamma 因子。然后把积分从一处切开，用上一章的 theta 恒等式把小尺度搬到大尺度，两个积分参数就显出对称性。

## 112.1 插入 Gamma 因子

对复数 $z$ 满足 $\operatorname{Re}z>0$，定义
$$
 \Gamma(z)=\int_0^\infty e^{-u}u^{z-1}\,\mathrm du.
$$
积分在零附近由幂次控制，无穷远由指数衰减控制，故绝对收敛；如第 105 章的积分差商估计，额外的 $\log u$ 因子不会破坏半平面紧子集上的可积界，所以它在该半平面全纯。分部积分给 $\Gamma(z+1)=z\Gamma(z)$，在两端的边界均因 $\operatorname{Re}z>0$ 消失。因此可反复定义
$$
 \Gamma(z)=\frac{\Gamma(z+m)}{z(z+1)\cdots(z+m-1)}
$$
于 $\operatorname{Re}z>-m$、分式有定义处；相邻定义由递推一致。这给出它的亚纯延拓，可能极点位于非正整数。

在 $\operatorname{Re}s>1$ 定义完成的 zeta 函数
$$
 \Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s).
$$
由[上一章](111_gaussian_periodization_and_theta_transformation.md)的 $\Theta(t)-1=2\sum_{n\ge1}e^{-\pi n^2t}$ 有
$$
 \begin{aligned}
 \tfrac12\int_0^\infty(\Theta(t)-1)t^{s/2-1}\,\mathrm dt
 &=\sum_{n\ge1}\int_0^\infty e^{-\pi n^2t}t^{s/2-1}\,\mathrm dt\\
 &=\sum_{n\ge1}(\pi n^2)^{-s/2}\Gamma(s/2)=\Lambda(s).
 \end{aligned}
 \tag{112.1}
$$
交换和与积分是绝对合法的：令 $\sigma=\operatorname{Re}s>1$，各绝对值积分之和正是 $\pi^{-\sigma/2}\Gamma(\sigma/2)\sum_{n\ge1}n^{-\sigma}<\infty$，由代换 $u=\pi n^2t$ 算出。

## 112.2 将零到一的积分翻到一以上

由 (111.3) 对 $0<t\le1$ 有
$$
 \Theta(t)-1=t^{-1/2}(\Theta(1/t)-1)+t^{-1/2}-1.
$$
在 (112.1) 的零到一部分代入，并令 $u=1/t$。第一项化为
$$
 \tfrac12\int_1^\infty(\Theta(u)-1)u^{(1-s)/2-1}\,\mathrm du .
$$
另外两个简单幂函数的积分在 $\operatorname{Re}s>1$ 为 $\tfrac12\int_0^1(t^{(s-1)/2-1}-t^{s/2-1})\,\mathrm dt=1/(s-1)-1/s$。与原积分的一以上部分相加，得到
$$
 \Lambda(s)=\frac1{s-1}-\frac1s+
 \tfrac12\int_1^\infty(\Theta(t)-1)
       \left(t^{s/2-1}+t^{(1-s)/2-1}\right)\,\mathrm dt .
 \tag{112.2}
$$
最后一个积分在整个复平面全纯：$\Theta(t)-1=O(e^{-\pi t})$ 对 $t\ge1$，在任意复紧集上两个幂函数均由某个固定的 $t^C$ 控制。复差商中加入的 $\log t$ 和一小段幂次仍被指数衰减吸收，因此如命题 105.1 可逐次微分。式 (112.2) 由此延拓了 $\Lambda$，且只有零处留数 $-1$、一处留数 $1$ 的两个一阶极点。因为第 107 章已给 $\zeta$ 的亚纯延拓，$\Gamma$ 也已延拓，三因子定义与 (112.2) 在右半平面相等，由亚纯函数的恒等定理在全复平面为同一函数。

## 112.3 两个参数的位置可以交换

**定理 112.1（完成 zeta 的对称方程）。** 在亚纯函数意义下有
$$
 \Lambda(s)=\Lambda(1-s).
 \tag{112.3}
$$
函数
$$
 \xi(s)=\tfrac12s(s-1)\Lambda(s)
$$
为整函数，满足 $\xi(s)=\xi(1-s)$，且 $\xi(0)=\xi(1)=1/2$。

**证明。** 在 (112.2) 将 $s$ 换成 $1-s$：两个简单分式相加的结果不变，积分中两个幂函数的位置互换，所以 (112.3) 成立。因 $\Lambda$ 只有显式的两个一阶极点，而 $s(s-1)$ 在零、一处各有一次零点，乘积延拓为整函数。代入其明确主部，零处得到 $\tfrac12(s-1)(-1)$ 的极限 $1/2$，一处得到 $\tfrac12s$ 的极限 $1/2$；其余全纯部分在这两点乘 $s(s-1)$ 后归零。又 $s(s-1)=(1-s)((1-s)-1)$，所以整函数也有相同的对称性。证毕。

例如 $\Lambda(2)=\pi^{-1}\Gamma(1)\zeta(2)=\pi/6$；对称方程要求 $\Lambda(-1)$ 也等于 $\pi/6$。由 Gamma 递推、上一章用于 (111.1) 的高斯积分及第 107 章的特殊值，$\Gamma(-1/2)=-2\sqrt\pi$、$\zeta(-1)=-1/12$，三因子乘积确为 $\pi/6$。这条方程表述的是完成函数的等式；若只比较 $\zeta(2)$ 和 $\zeta(-1)$ 本身，两值当然不相等。

## 习题

<div data-mb-exercise="ch112-ex01">

直接由 Gamma 积分证明 $\Gamma(1)=1$ 与 $\Gamma(1/2)=\sqrt\pi$。因此在 $s=1$，$\Lambda$ 的留数为何恰等于 $\zeta$ 的留数？

</div>

<div data-mb-exercise="ch112-ex02">

由 Gamma 递推确定 $\Gamma(s/2)$ 在 $s=0$ 的一阶主项。结合 $\zeta(0)=-1/2$，独立于 (112.2) 核对 $\Lambda$ 在零处的留数。

</div>

<div data-mb-exercise="ch112-ex03">

计算 $\Lambda(4)$ 和 $\Lambda(-3)$，通过 $\Gamma$ 递推与相关 zeta 值检查 (112.3) 在这两个点的对称性。

</div>

<div data-mb-exercise="ch112-ex04">

从 (112.2) 单独推出 $\xi(0)=\xi(1)=1/2$，并对 $\xi(s)=\xi(1-s)$ 求导，得到两个端点导数之间的关系。

</div>

<div data-mb-exercise="ch112-ex05">

由对称方程证明 $\Lambda$ 在 $s=1/2$ 处的所有奇数阶导数均为零。说明为什么这一事实只提供中心对称性，并不能断言 $\Lambda(1/2)$ 本身为零。

</div>
