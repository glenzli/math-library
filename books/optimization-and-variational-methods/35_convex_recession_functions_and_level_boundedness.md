# 第三十五章　凸函数走到无穷远时是否仍有下降方向：后退函数与子水平集有界性

第三十三、三十四章讨论了扰动值函数与闭凸对偶，但一个凸问题即使具有良好的局部结构，也可能因为可行点逃向无穷远而没有达到最优值。本章在有限维空间建立一套刻画无穷远几何的工具：对闭凸集定义后退锥，对真下半连续凸函数定义后退函数，证明方向上的渐近割线斜率与基点无关。再通过共轭函数的有效域及后退函数的符号，给出所有非空子水平集何时必紧的精确判据。

## 35.1　闭凸集无界时一定具有无穷射线方向

设 $C\subset\mathbb R^n$ 为非空闭凸集，定义其后退锥

$$
 \operatorname{rec}C=\{d\in\mathbb R^n:
                       x+td\in C\ \text{对所有 }x\in C,t\ge0\}.
 \tag{35.1}
$$

它是闭凸锥。实际上，每个条件 $x+td\in C$ 对 $d$ 都给闭凸集；它们交集闭凸，且定义直接说明非负缩放保持。这个集合收录的是整条向外无穷射线都可保持在 $C$ 内的方向，而不仅仅是一个边界点处局部可行的方向。

**引理 35.1（一个起点足够确定后退方向）。** 若存在 $x_0\in C$ 使 $x_0+td\in C$ 对全部 $t\ge0$ 成立，则 $d\in\operatorname{rec}C$。

**证明。** 任意取 $x\in C,s\ge0$，选 $t\ge s$ 且 $t>0$。凸组合

$$
 (1-s/t)x+(s/t)(x_0+td)=x+sd+(s/t)(x_0-x)\in C.
$$

令 $t\to\infty$，由 $C$ 闭，得到 $x+sd\in C$，故满足定义。证毕。

**定理 35.2（非空闭凸集的有界判据）。** $C$ 有界当且仅当 $\operatorname{rec}C=\{0\}$。更一般地，若 $x_j\in C$、$\|x_j-x_0\|\to\infty$，且

$$
 (x_j-x_0)/\|x_j-x_0\|\longrightarrow d
$$

对固定 $x_0\in C$ 成立，则 $d\in\operatorname{rec}C$ 且 $\|d\|=1$。

**证明。** 若有一个非零后退方向，任意起点沿它形成无界射线，集必无界。反过来，若 $C$ 无界，选上述远端序列；由于单位球面紧，可取子列使归一化方向收敛到某单位向量 $d$。固定 $s\ge0$，充分大的 $j$ 有 $s\le\|x_j-x_0\|$，所以

$$
 x_0+s\frac{x_j-x_0}{\|x_j-x_0\|}
  =\left(1-\frac{s}{\|x_j-x_0\|}\right)x_0
       +\frac{s}{\|x_j-x_0\|}x_j\in C .
$$

闭性给 $x_0+sd\in C$。引理35.1 使此方向属于整个集合的后退锥。第二个结论也正是这一论证的直接结果。证毕。

有限维性在这里通过单位球面的紧性使用。若改成无限维 Hilbert 空间，无界序列的单位方向可能无强收敛子列，必须另加条件，不能直接照搬这个证明。

## 35.2　凸函数沿方向的渐近割线斜率

设 $f:\mathbb R^n\to(-\infty,+\infty]$ 是真下半连续凸函数；“真”表示有效域 $\operatorname{dom}f=\{x:f(x)<+\infty\}$ 非空，且函数从不取 $-\infty$。固定任意 $x\in\operatorname{dom}f$ 和方向 $d$，考察

$$
 R_x(t,d)=\frac{f(x+td)-f(x)}t,\qquad t>0.
$$

允许其为 $+\infty$。由凸性，对 $0<s<t$，

$$
 f(x+sd)\le(1-s/t)f(x)+(s/t)f(x+td),
$$

故 $R_x(s,d)\le R_x(t,d)$。所以它对 $t$ 单调不减，有极限（允许 $+\infty$）。极限不能为 $-\infty$，因为例如 $R_x(1,d)$ 是实数或 $+\infty$，均为全部 $t\ge1$ 时的下界。

**定理 35.3（后退函数与基点无关）。** 对每个 $d$，

$$
 f^\infty(d):=\lim_{t\to\infty}
                  \frac{f(x+td)-f(x)}t
     =\sup_{t>0}\frac{f(x+td)-f(x)}t
 \tag{35.2}
$$

的值不依赖 $x\in\operatorname{dom}f$，而且

$$
 \operatorname{rec}(\operatorname{epi}f)
          =\{(d,r)\in\mathbb R^{n+1}:r\ge f^\infty(d)\}.
 \tag{35.3}
$$

这里 $\operatorname{epi}f=\{(x,\eta):\eta\ge f(x)\}$ 是闭凸的上图集。由于 $r$ 为实数，若 $f^\infty(d)=+\infty$，右端不含该方向的任何有限高度分量。

**证明。** 对任意基点 $x$，若单调极限有限，记其为 $L$。则对所有 $t>0$ 有 $f(x+td)\le f(x)+tL$，故 $(x,f(x))+t(d,L)\in\operatorname{epi}f$。由引理35.1 在 $\mathbb R^{n+1}$ 的版本，$(d,L)\in\operatorname{rec}(\operatorname{epi}f)$；于是对任意其他 $y\in\operatorname{dom}f$，

$$
 f(y+td)\le f(y)+tL,\qquad t\ge0.
$$

所以从 $y$ 出发的斜率极限至多 $L$，特别也是有限值。交换 $x,y$ 重做该论证，得到两个极限相等。若某个基点的极限是 $+\infty$，那么不可能另有基点给有限极限（否则同样论证会迫使前者有限），故所有极限都是 $+\infty$。这证明基点无关。

若 $(d,r)\in\operatorname{rec}(\operatorname{epi}f)$，则从 $(x,f(x))$ 出发的射线满足 $f(x+td)\le f(x)+tr$，所以 $f^\infty(d)\le r$。反之若此不等式成立且 $r$ 有限，由割线斜率上界，从任意 $(x,\eta)\in\operatorname{epi}f$ 出发都满足 $f(x+td)\le f(x)+tr\le \eta+tr$，故 $(d,r)$ 为后退方向。证毕。

由上图等式 (35.3) 及后退锥性质，可知 $f^\infty$ 是真下半连续凸且正齐次的函数：其上图闭凸，且后退锥对非负缩放封闭；对正缩放还可逆向缩放得到齐次等式，且 $f^\infty(0)=0$。这一结论意味着渐近方向的几何是一阶齐次的，即使原函数不是齐次函数。

## 35.3　后退函数等于共轭有效域的支撑函数

回顾第三、三十四章的共轭定义和闭凸双共轭定理：

$$
 f^*(p)=\sup_x(p\cdot x-f(x)),\qquad
 f(x)=\sup_{p\in\operatorname{dom}f^*}(p\cdot x-f^*(p)).
$$

这里真下半连续凸性保证 $f=f^{**}$ 且 $f$ 有某个有效仿射下界（所以 $\operatorname{dom}f^*$ 非空）。这为后退函数提供另一种精确表达。

**定理 35.4（后退函数的支撑表示）。** 对任意 $d\in\mathbb R^n$，

$$
 f^\infty(d)=\sup_{p\in\operatorname{dom}f^*}p\cdot d.
 \tag{35.4}
$$

**证明。** 对固定 $p$ 使 $f^*(p)<\infty$，取 $x\in\operatorname{dom}f$，由共轭下界得

$$
 \frac{f(x+td)-f(x)}t
    \ge p\cdot d+\frac{p\cdot x-f^*(p)-f(x)}t.
$$

令 $t\to\infty$，得到 $f^\infty(d)\ge p\cdot d$，任取有效 $p$ 给右端的上确界作为下界。若上确界为 $+\infty$，即得等号；若有限，记为 $M$。由双共轭表示，

$$
 \begin{aligned}
 f(x+td)&=\sup_{p\in\operatorname{dom}f^*}
                       (p\cdot x-f^*(p)+t p\cdot d)\\
 &\le f(x)+tM.
 \end{aligned}
$$

除以 $t$ 并令 $t\to\infty$ 得 $f^\infty(d)\le M$。证毕。

所以 $f^\infty$ 可以仅由共轭有效域这一集合读出。比如线性函数 $f(x)=c\cdot x+b$ 的共轭有效域是单点 $\{c\}$，因而 $f^\infty(d)=c\cdot d$。若 $f$ 是范数 $\|x\|$（任意有限维范数），则其后退函数正好为 $\|d\|$，也可由直接从原点计算 (35.2) 得到。

## 35.4　子水平集的后退锥与存在性

设实数 $\alpha$ 使子水平集 $C_\alpha=\{x:f(x)\le\alpha\}$ 非空。它是闭凸集。

**定理 35.5（全部非空子水平集的紧性判据）。** 对每个非空的 $C_\alpha$，

$$
 \operatorname{rec}C_\alpha=\{d:f^\infty(d)\le0\}.
 \tag{35.5}
$$

因此以下两条等价：

- 所有非空有限实数水平的子水平集都紧；
- $f^\infty(d)>0$ 对每个非零 $d$ 成立（允许 $+\infty$）。

在这两个条件下，$f$ 的全局极小值有限且可达到。

**证明。** 若 $f^\infty(d)\le0$，由 (35.3) 或割线斜率上界，$f(x+td)\le f(x)$ 对所有 $x\in C_\alpha,t\ge0$ 成立。所以 $d\in\operatorname{rec}C_\alpha$。反过来若 $d\in\operatorname{rec}C_\alpha$，取 $x\in C_\alpha$，则

$$
 \frac{f(x+td)-f(x)}{t}
       \le\frac{\alpha-f(x)}t\longrightarrow0.
$$

故 $f^\infty(d)\le0$。定理35.2 给闭凸 $C_\alpha$ 有界当且仅当其后退锥只有零；在有限维，闭且有界等价于紧。由 (35.5)，该条件对所有非空子水平集相同，给两条等价性（真函数至少有一个非空子水平集）。

最后取任意 $x_0\in\operatorname{dom}f$，则 $C_{f(x_0)}$ 非空紧，且 $f$ 下半连续，故其上的下确界达到。详细地，选择极小化序列，紧性给收敛子列，若下确界为 $-\infty$，下半连续将使极限点取 $-\infty$，与真性矛盾；否则极限点函数值至多有限下确界，取等。子水平集外的函数值都大于 $f(x_0)$，故此极小点也是全局极小点。证毕。

若某非零 $d$ 满足 $f^\infty(d)<0$，则 $f(x+td)\le f(x)+tf^\infty(d)$ 随 $t\to\infty$ 趋 $-\infty$，所以全局下确界是 $-\infty$。但只知 $f^\infty(d)\ge0$ 并不能保证最小值存在；零后退方向需要仔细处理。

**例 35.6。** 对 $f(x)=e^x$（$x\in\mathbb R$），从 $x=0$ 计算 (35.2) 得

$$
 f^\infty(d)=
 \begin{cases}+\infty,&d>0,\\0,&d\le0.\end{cases}
$$

原函数下确界为零，却不取到；当 $d<0$ 的射线奔向负无穷远时，函数值接近零。另一方面常函数 $g(x)=0$ 的后退函数恒零，但每一点都是极小点，也没有紧子水平集。因此“严格正后退函数”是紧子水平集的充要条件、是极小值存在的充分条件，并非单独仅讨论极小值存在时的必要条件。

**小结。** 非空闭凸集无界必有后退射线；闭凸函数的方向无穷斜率通过上图后退锥获得基点无关性，并等于共轭有效域的支撑函数。其符号准确描述所有非空子水平集的后退方向。这一工具将在下一章用于部分极小化的闭性与可达性。

## 习题

<div data-mb-exercise="ch35-ex01">

令 $C=\{(x,y):y\ge x^2\}$。从定义或沿 $(0,0)$ 出发的射线判断 $\operatorname{rec}C$，并说明此集合无界。

</div>

<div data-mb-exercise="ch35-ex02">

对 $f(x)=\max(2x,-x)$，计算 $f^\infty(d)$ 与 $\operatorname{dom}f^*$，核对 (35.4)。判断该函数的全部非空子水平集是否紧。

</div>

<div data-mb-exercise="ch35-ex03">

设 $f(x)=\|Ax-b\|_2^2$，其中 $A:\mathbb R^n\to\mathbb R^m$ 为线性映射。求 $f^\infty(d)$，并说明子水平集紧的充要条件是什么。若条件不成立，是否仍可能存在极小点？

</div>

<div data-mb-exercise="ch35-ex04">

若 $f=\iota_C$ 是非空闭凸集 $C$ 的示性函数（集内零、集外 $+\infty$），证明 $f^\infty=\iota_{\operatorname{rec}C}$。

</div>

<div data-mb-exercise="ch35-ex05">

对 $f(x,y)=x+|y|$，求后退函数，找出一个负后退方向，并解释该函数的全局下确界。另给一个非零的零后退方向。

</div>
