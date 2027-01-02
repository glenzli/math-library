# 第五十一章　Moreau 包络与近端映射

Moreau 包络通过在凸函数中加入二次距离项并取最小值产生具有 Lipschitz 连续导数的近似函数。相应近端映射与原函数的次微分之间存在精确关系。本章证明近端映射和残差映射的非扩张性、包络的可微性及逼近界，并推导共轭公式与 Moreau 分解。

## 51.1　近端映射及次微分条件

设 $f$ 在全实线上有限且凸，$\lambda>0$。定义
$$
 P_\lambda f(x)=\mathop{\mathrm{arg\,min}}_{y\in\mathbb R}
       \left(f(y)+\frac{(y-x)^2}{2\lambda}\right),\qquad
 E_\lambda f(x)=\min_{y\in\mathbb R}
       \left(f(y)+\frac{(y-x)^2}{2\lambda}\right).
 \tag{51.1}
$$
后一函数称为 **Moreau 包络**，前者为相应的近端映射。因为 $f$ 有全局仿射下界，目标函数加入正二次项后在 $|y|\to\infty$ 时趋于 $+\infty$，且为连续严格凸函数，故在某紧区间内取得最小值，且最小点唯一。取 $p=P_\lambda f(x)$，由支撑斜率判据，相应的最优性条件为
$$
                 p=P_\lambda f(x)
       \quad\Longleftrightarrow\quad
                 \frac{x-p}{\lambda}\in\partial f(p).
 \tag{51.2}
$$
确实，二次项的斜率是 $(p-x)/\lambda$，将它加至 $f$ 的次微分区间后，目标函数达到最小值当且仅当所得区间包含零。

对 $p=P_\lambda f(x)$、$q=P_\lambda f(y)$，根据式（51.2）应用次微分的单调性，得到
$$
                       (x-y)(p-q)\ge(p-q)^2 .
 \tag{51.3}
$$
若 $x\ge y$，则由式（51.3）知 $p-q$ 不能为负；若 $p-q>0$，除以 $p-q$ 得 $p-q\le x-y$，而 $p=q$ 时亦成立，故 $0\le p-q\le x-y$。故近端映射 $P_\lambda f$ 与残差映射 $x\mapsto x-P_\lambda f(x)$ 都非减，且都是 $1$-Lipschitz。残差映射的 Lipschitz 估计将在包络求导中使用。

## 51.2　包络的可微性与逼近误差

**定理 51.1（包络的可微性与误差估计）。** $E_\lambda f$ 有限且凸，在每点可微，且
$$
                 (E_\lambda f)'(x)=\frac{x-P_\lambda f(x)}{\lambda}.
 \tag{51.4}
$$
导数的 Lipschitz 常数至多为 $1/\lambda$。若 $s\in\partial f(x)$，还有
$$
            0\le f(x)-E_\lambda f(x)\le\frac{\lambda s^2}{2}.
 \tag{51.5}
$$
因此 $\lambda\downarrow0$ 时包络逐点单调上升到原函数。

**证明。** 对于两个输入及其凸组合，将两个最小点的同权凸组合作为后者的候选点；由 $f$ 的凸性与平方项的联合凸性，得包络凸。将 $p=P_\lambda f(x)$ 作为输入 $x+h$ 的候选点，得
$$
 E_\lambda f(x+h)-E_\lambda f(x)
       \le \frac{x-p}{\lambda}h+\frac{h^2}{2\lambda}.
$$
反过来将 $p_h=P_\lambda f(x+h)$ 作为输入 $x$ 的候选点，得
$$
 E_\lambda f(x+h)-E_\lambda f(x)
       \ge \frac{x+h-p_h}{\lambda}h-\frac{h^2}{2\lambda}.
$$
由近端映射的 Lipschitz 性知 $p_h\to p$，两侧在除以 $h$ 后（负 $h$ 时反向）得到相同的差商极限；Lipschitz 常数由残差映射的 Lipschitz 界得到。

式（51.5）的左侧取候选点 $y=x$ 即得。对右侧，用 $f(y)\ge f(x)+s(y-x)$；对仿射下界加二次项后取最小值，得到 $E_\lambda f(x)\ge f(x)-\lambda s^2/2$。减小 $\lambda$ 使各候选点对应的二次惩罚项不减，故最小值随之不减。再由式（51.5）得到极限。

![参数为一时绝对值函数、Moreau 包络、软阈值近端映射与截断包络导数](figures/51_moreau_absolute_value.svg)

**图 51.1　绝对值函数的 Moreau 包络与近端分解。** 取 $f(x)=|x|$、$\lambda=1$，由式（51.2）得 $P_1f(x)=\operatorname{sgn}(x)(|x|-1)_+$。代回最小化式，$E_1f(x)=x^2/2$（$|x|\le1$），$E_1f(x)=|x|-1/2$（$|x|\ge1$）。右图中的残差 $r(x)=x-P_1f(x)=\max(-1,\min(1,x))$，恰为包络导数，且两条映射逐点相加得到 $x$。两段公式在 $x=-1$ 的单侧导数均为 $-1$，在 $x=1$ 的单侧导数均为 $1$；原函数在零点仍不可微。

## 51.3　共轭公式与 Moreau 分解

沿用 [上一章](50_fenchel_conjugates_and_strong_convexity.md) 的共轭记法。合并两个上确界并令 $z=x-y$，有
$$
 \begin{aligned}
 (E_\lambda f)^*(s)
   &=\sup_{x,y}\bigl(sx-f(y)-(y-x)^2/(2\lambda)\bigr)\\
   &=\sup_y(sy-f(y))+\sup_z(sz-z^2/(2\lambda))
     =f^*(s)+\lambda s^2/2 .
 \end{aligned}
 \tag{51.6}
$$
上述变换无需交换极限或极值的不等式：$-\min_y=\sup_y(-\cdot)$，变量 $(x,y)\leftrightarrow(z,y)$ 为双射；$\sup_z(sz-z^2/(2\lambda))=\lambda s^2/2$ 为有限值，故即使 $f^*(s)=+\infty$，等式仍在扩展实值意义下成立。因此对凸函数取 Moreau 包络，在 Fenchel 共轭中对应于添加二次项。

以下推导近端点分解。为使式（51.7）有定义，对可能取 $+\infty$ 的共轭函数 $f^*$，近端映射的最小化式按（51.1）在其有效定义域上解释；本节将直接构造该输入下的唯一最小点，而不套用有限值函数的存在性结论。给定 $x$，令 $p=P_\lambda f(x)$、$s=(x-p)/\lambda$。由式（51.2）和 Fenchel–Young 等号，
$$
                 f^*(s')\ge s'p-f(p)=f^*(s)+p(s'-s).
$$
因为 Fenchel–Young 等式给 $f^*(s)=sp-f(p)$ 为有限值，上式对所有 $s'$（含 $f^*(s')=+\infty$）成立。因此 $p$ 是 $f^*$ 在 $s$ 的次梯度。对函数 $s'\mapsto f^*(s')+\frac{\lambda}{2}(s'-x/\lambda)^2$，比较其在 $s'$ 与 $s$ 处的函数值，支撑下界的线性项由 $p+\lambda(s-x/\lambda)=0$ 抵消，故差值至少为 $\lambda(s'-s)^2/2$。所以其唯一最小点是 $s$，即
$$
                    x=P_\lambda f(x)+\lambda P_{1/\lambda} f^*(x/\lambda).
 \tag{51.7}
$$
即使共轭函数取扩展实值，上述论证仍保证分解中的共轭近端点存在且唯一。Moreau 分解中近端参数与输入均需按式（51.7）缩放。

## 习题

<div data-mb-exercise="ch51-ex01">

**习题 51.1（绝对值函数的近端映射）。** 对 $f(x)=|x|$，求 $P_\lambda f(x)$ 与 $E_\lambda f(x)$。在 $|x|=\lambda$ 时核对左右的包络导数是否接得上。

</div>

<div data-mb-exercise="ch51-ex02">

**习题 51.2（二次函数的包络）。** 对 $f(x)=m x^2/2$、$m>0$，直接最小化式（51.1），求近端点和包络。包络导数的 Lipschitz 常数是多少？当 $m\to\infty$，它怎样接近定理的上界？

</div>

<div data-mb-exercise="ch51-ex03">

**习题 51.3（仿射函数的包络误差）。** 对仿射函数 $f(x)=bx+c$，求近端点与包络；再检查式（51.5）的上界是否可以取等。

</div>

<div data-mb-exercise="ch51-ex04">

**习题 51.4（正部函数的 Moreau 分解）。** 令 $f(x)=\max(0,x)$。用式（51.2）求 $P_\lambda f(x)$。已知共轭在 $[0,1]$ 上为零、其他地方为无穷，用投影直接计算 $P_{1/\lambda}f^*(x/\lambda)$，并核对式（51.7）。

</div>

<div data-mb-exercise="ch51-ex05">

**习题 51.5（趋近不可微点时的包络导数）。** 回到第 1 题，令 $\lambda\downarrow0$，让观测位置也随之移动为 $x=c\lambda$（$c$ 固定）。说明包络导数的极限如何依赖 $c$。同一角点出现多个这样的极限，和包络逐点趋于原函数矛盾吗？

</div>

[本章习题解答](SOLUTIONS.md#第五十一章)
