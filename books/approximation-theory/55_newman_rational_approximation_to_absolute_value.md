# 第五十五章　Newman 有理逼近：怎样以几何节点逼近绝对值

函数 $|x|$ 在原点的尖角破坏了解析性，因此不能期待单一的 Bernstein 椭圆为它的全区间多项式逼近提供几何收敛。若允许分母，则可以在不同尺度上分配零点，让一个有理式在原点附近保持有限，而离开原点以后迅速逼近正确的两条直线。本章构造一个完全显式的有理逼近，并证明其误差为根指数级。

## 55.1 逼近某个尖角，不意味着分母在实轴有极点

记 $\mathcal R_N$ 为实系数有理函数 $p/q$ 的类：$\deg p,\deg q\le N$，且 $q$ 在 $[-1,1]$ 上无零点。定义最佳误差

$$
E_N=\inf_{r\in\mathcal R_N}\||x|-r(x)\|_{\infty,[-1,1]}.
$$

这里不需要假设下确界已经实现，只要能构造一个允许的 $r$，便能给它上界；任意允许的 $r$ 具有的统一下界，也会传给 $E_N$。

取整数 $n\ge4$，令 $\alpha=e^{-1/\sqrt n}$，定义

$$
P_n(x)=\prod_{j=0}^{n-1}(x+\alpha^j),\qquad
r_n(x)=x\frac{P_n(x)-P_n(-x)}{P_n(x)+P_n(-x)}.
$$

这是 Newman 型构造。分子次数至多 $n+1$、分母次数至多 $n$，故只需证分母没有区间零点。对任何 $x>0$，$|x-\alpha^j|<x+\alpha^j$，所以 $|P_n(-x)|<P_n(x)$，两者之和严格正；在零点其值为 $2P_n(0)>0$，而分母是偶函数。故在整个实轴分母均为正，并且 $r_n$ 本身为偶函数，属于 $\mathcal R_{n+1}$。

## 55.2 原点附近的误差由区域宽度控制

由于对称性只需考虑 $x\in[0,1]$。令最后一个节点为 $a_n=\alpha^{n-1}$。若 $0\le x\le a_n$，则 $P_n(x)\ge P_n(-x)\ge0$，从而

$$
0\le r_n(x)\le x,\qquad |r_n(x)-x|\le a_n=e^{-(n-1)/\sqrt n}.
$$

在这一范围没有必要追求很好的相对逼近，因为目标函数的绝对值本身已很小。重要的是，允许误差较大的区域随次数快速缩小。

## 55.3 离开原点后存在许多同时起作用的因子

若 $a_n\le x\le1$，令

$$
t=-\sqrt n\log x\in[0,n-1],\qquad
Q(x)=\frac{P_n(-x)}{P_n(x)}.
$$

每个因子的模长都不大于一。当某个整数 $0\le j\le n-1$ 满足 $|j-t|\le\sqrt n$ 时，$\alpha^j/x\in[e^{-1},e]$，所以

$$
\frac{|x-\alpha^j|}{x+\alpha^j}\le
\frac{e-1}{e+1}=\beta<1.
$$

由于 $n-1\ge\sqrt n$，区间 $[t-\sqrt n,t+\sqrt n]\cap[0,n-1]$ 长度至少 $\sqrt n$，其中至少有 $\lfloor\sqrt n\rfloor$ 个整数。因此

$$
|Q(x)|\le\beta^{\lfloor\sqrt n\rfloor}.
$$

而由构造

$$
r_n(x)-x=-\frac{2xQ(x)}{1+Q(x)}.
$$

因为 $|Q|<1$ 且 $x\le1$，得

$$
|r_n(x)-x|\le
\frac{2\beta^{\lfloor\sqrt n\rfloor}}{1-\beta^{\lfloor\sqrt n\rfloor}}
\le\frac{2}{1-\beta}\exp\left(-\frac{|\log\beta|}{2}\sqrt n\right).
$$

后一步用到 $\lfloor\sqrt n\rfloor\ge\sqrt n/2$。注意控制误差的不是某个特别接近 $x$ 的单独节点，而是半径约 $\sqrt n$ 的指数尺度窗口内所有因子的乘积。

## 55.4 根指数而非全指数

合并两个区域，且利用 $(n-1)/\sqrt n\ge\sqrt n/2$，得到明确的常数 $C,c>0$，与 $n$ 无关，使

$$
E_{n+1}\le\|r_n-|x|\|_\infty\le C e^{-c\sqrt n}
$$

对 $n\ge4$ 成立。例如可取 $C=2/(1-\beta)$ 和 $c=\frac12\min(1,|\log\beta|)$。次数与误差的这种关系称为根指数收敛。它比任意固定的代数幂 $n^{-p}$ 更快，但比几何型 $e^{-cn}$ 慢。

这不是最佳有理逼近常数的精确渐近，只是一个可检查的构造上界。下一章将证明，一般允许的有理函数也无法把根指数尺度整体改成几何尺度。

作为一个简单的几何解释，设置对数节点间距约为 $1/\sqrt n$，使最靠近零点的节点位于 $e^{-O(\sqrt n)}$；另一方面，在每个固定对数尺度窗口内可以安排约 $\sqrt n$ 个因子。如果让节点过分集中或过分稀疏，就可能损失这两个效果中的一个。

## 55.5 习题

<div data-mb-exercise="ch55-ex01">

证明 $r_n$ 是偶有理函数，其分母在整条实轴上严格为正。分别给出 $n$ 偶数、奇数时分子与分母的准确次数。

</div>

<div data-mb-exercise="ch55-ex02">

证明当 $0\le x\le\alpha^{n-1}$ 时，$0\le r_n(x)\le x$。在各正节点 $x=\alpha^j$ 上，$r_n(x)$ 的确切值是多少？

</div>

<div data-mb-exercise="ch55-ex03">

详细证明当 $t\in[0,n-1]$、$n\ge4$ 时，$[t-\sqrt n,t+\sqrt n]\cap[0,n-1]$ 至少包含 $\lfloor\sqrt n\rfloor$ 个整数，并推导对应因子的 $\beta$ 界。

</div>

<div data-mb-exercise="ch55-ex04">

若改用节点 $\alpha^j$，其中 $\alpha=e^{-\gamma}$ 且 $0<\gamma\le1$，说明怎样由同样的构造得到两个误差尺度 $e^{-(n-1)\gamma}$ 与 $\beta^{\lfloor1/\gamma\rfloor}$（要求 $n-1\ge1/\gamma$）。为什么选择 $\gamma\asymp n^{-1/2}$ 会平衡它们？

</div>

<div data-mb-exercise="ch55-ex05">

若要逼近 $[-L,L]$ 上的 $|x|$，$L>0$，写出由 $r_n$ 直接伸缩而来的函数，并给出误差和次数界。

</div>

[本章习题解答](SOLUTIONS.md#第五十五章)
