# 第八十八章 Tseng 前向–后向–前向法及单调复合包含

第87章研究只有集合约束的单调变分不等式。实际问题还可能有非光滑凸项的次梯度以及单调却不一定来自势函数的 Lipschitz 映射。本章研究 Tseng 前向–后向–前向（FBF）分裂：一次非光滑近端计算加两次单调映射评价，在一般 Lipschitz 单调条件下实现可控的残差与遍历差。

## 88.1 复合包含与更新结构

设 $f:\mathbb R^d\to(-\infty,\infty]$ 为恰当下半连续凸函数，$B:\mathbb R^d\to\mathbb R^d$ 为单调、$L$-Lipschitz 映射，$L>0$。考虑求解

$$
0\in\partial f(x_*)+B(x_*).
$$

假设存在解。取固定 $0<\gamma<1/L$，从任意 $x^0\in\mathbb R^d$ 开始，

$$
y^k=\operatorname{prox}_{\gamma f}(x^k-\gamma B(x^k)),\qquad
x^{k+1}=y^k-\gamma(B(y^k)-B(x^k)).
$$

这里 $\operatorname{prox}_{\gamma f}$ 最小化 $\gamma f(u)+\|u-v\|^2/2$。第一步的后向映射处理非光滑项；第二个前向修正处理 $B$ 在两点之间的差。只有 $y^k$ 保证落在 $f$ 的有效定义域，$x^{k+1}$ 可以不在其中，因此我们假设 $B$ 在全空间定义。若 $f=I_C$ 是指标函数，这一算法也可解 $C$ 上的变分不等式，但它与第87章的两次投影一般不同。

## 88.2 真实残差与核心距离恒等式

一步记为 $x,y,x^+$，定义

$$
v=\frac{x-y}{\gamma}-B(x)+B(y).
$$

近端最优性给 $(x-y)/\gamma-B(x)\in\partial f(y)$，故 $v\in\partial f(y)+B(y)$，且 $x-x^+=\gamma v$。由 Lipschitz 条件，

$$
\|v\|\le(\gamma^{-1}+L)\|x-y\|.
$$

对任意 $z\in\operatorname{dom}f$，次梯度支持不等式给

$$
f(y)-f(z)+\langle B(y),y-z\rangle\le\langle v,y-z\rangle.
$$

由 $x^+=x-\gamma v$，直接展开平方得到恒等式

$$
2\gamma\langle v,y-z\rangle
=\|x-z\|^2-\|x^+-z\|^2-\|x-y\|^2+\|x^+-y\|^2.
$$

而 $x^+-y=\gamma(B(x)-B(y))$，故 $\|x^+-y\|\le\gamma L\|x-y\|$。整理为核心不等式

$$
\boxed{
2\gamma[f(y)-f(z)+\langle B(y),y-z\rangle]
\le \|x-z\|^2-\|x^+-z\|^2-(1-\gamma^2L^2)\|x-y\|^2 .
}
$$

若取解 $x_*$，由 $-B(x_*)\in\partial f(x_*)$ 及 $B$ 单调性，方括号非负；若取任意比较点，单调性还允许将左边 $B(y)$ 缩小为 $B(z)$。

## 88.3 有限维收敛及遍历复合差

记 $c=1-\gamma^2L^2>0$。取任一解 $z=x_*$，核心不等式说明 $\|x^k-x_*\|$ 非增且 $c\sum_k\|x^k-y^k\|^2\le\|x^0-x_*\|^2$。所以 $x^k$ 有界、$x^k-y^k\to0$，$x^{k+1}-x^k=-\gamma v^k\to0$。令收敛子列 $x^{k_j}\to\bar x$；近端映射非扩张及 $B$ 连续使 $y^{k_j}\to\operatorname{prox}_{\gamma f}(\bar x-\gamma B(\bar x))$，另一方面该子列也收敛到 $\bar x$。因此 $\bar x$ 是包含的解。由 Fejér 距离非增，整个 $x^k$ 与 $y^k$ 收敛至 $\bar x$。

有限步中，

$$
\min_{0\le k<N}\|v^k\|\le
(\gamma^{-1}+L)\frac{\|x^0-x_*\|}{\sqrt{cN}}.
$$

这给可计算的真实包含残差 $v^k$，但仍是最小步残差上界。

令 $\bar y_N=N^{-1}\sum_{k=0}^{N-1}y^k$。对任意 $z\in\operatorname{dom}f$，由核心不等式、凸性和 $B$ 单调性，累加得到

$$
f(\bar y_N)-f(z)+\langle B(z),\bar y_N-z\rangle
\le \frac{\|x^0-z\|^2}{2\gamma N}.
$$

所以对有界比较集 $D\subseteq\operatorname{dom}f$，上述左端取上确界仍有 $O(1/N)$ 的界。这个量不是普通目标误差，因为一般 $B$ 未必有势函数；当 $B=\nabla h$ 且 $h$ 凸时，它也是与比较点线性化相关的复合差，但不能无条件把 $h(\bar y_N)$ 替换内积项来扩大左端。

## 88.4 强单调线性率及二次线性例

若 $B$ 是 $\mu$-强单调且 $f$ 仍为凸函数，则包含解唯一，且

$$
f(y)-f(x_*)+\langle B(y),y-x_*\rangle\ge\mu\|y-x_*\|^2.
$$

因此核心式加强为

$$
\|x^+-x_*\|^2\le \|x-x_*\|^2
-c\|x-y\|^2-2\gamma\mu\|y-x_*\|^2
\le (1-\tfrac12\min(c,2\gamma\mu))\|x-x_*\|^2.
$$

这是一般充分线性率，证法与第87章的强单调变分不等式类似，但这里 $c=1-\gamma^2L^2$。

举一个可手算的例子：$f(x)=a x^2/2$、$B(x)=b x$，$a,b\ge0$，$a+b>0$，若 $b>0$ 取 $0<\gamma<1/b$。则

$$
y=\frac{1-\gamma b}{1+\gamma a}x,\qquad
x^+=(1-\gamma b)y+\gamma b x
=\left(\gamma b+\frac{(1-\gamma b)^2}{1+\gamma a}\right)x.
$$

括号严格介于零与一（允许某些退化取边界参数时需另查），因为 $1-\theta=(1-\gamma b)\gamma(a+b)/(1+\gamma a)>0$。实际速度可比一般充分界更快。对纯旋转 $B=J$ 且 $f=0$，算法恰化为第87章无约束额外梯度步，证明它对没有凸势函数的单调映射也有意义。

## 习题

<div data-mb-exercise="ch88-ex01">

证明 FBF 的真实包含残差 $v$ 同时满足 $x-x^+=\gamma v$ 和 $\|v\|\le(\gamma^{-1}+L)\|x-y\|$，并说明步差很小为何可以作为近似包含求解的停止证书。

</div>
<div data-mb-exercise="ch88-ex02">

独立展开平方距离，证明第88.2节的核心距离恒等式。

</div>
<div data-mb-exercise="ch88-ex03">

设 $f=I_{[0,\infty)}$，$B(x)=x-1$，$\gamma=1/2$，$x^0=-4$。求第一步的 $y^0,x^1,v^0$。验证修正点可落在定义域外，并核对真实残差属于正确的包含。

</div>
<div data-mb-exercise="ch88-ex04">

设 $f(x)=x^2$、$B(x)=3x$，$\gamma=1/6$。求精确一步收缩率，并与第88.4节一般强单调充分界比较。

</div>
<div data-mb-exercise="ch88-ex05">

若 $B=0$，证明 FBF 退化为普通近端点法；若 $f=0$，证明在全空间上 FBF 与额外梯度步相同，并解释为何一般指标函数情形下两者不等价。

</div>

[本章习题解答](SOLUTIONS.md#第八十八章)
