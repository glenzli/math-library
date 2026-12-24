# 第八十七章 Korpelevich 额外梯度法、单调变分不等式及遍历差

前面的近端梯度法依赖光滑凸函数的梯度结构，而更一般的变分不等式可包含没有势函数的单调映射，例如旋转算子。对这样的映射，单次前向步即使步长很小也可能不收敛。本章研究 Korpelevich 额外梯度法：先借第一步探测映射，再用探测值从原点做第二次投影，由距离不等式给出全序列收敛、有限步残差和遍历差界。

## 87.1 变分不等式与额外梯度更新

设 $C\subset\mathbb R^d$ 为非空闭凸集，$F:C\to\mathbb R^d$ 满足

$$
\langle F(x)-F(y),x-y\rangle\ge0,\qquad
\|F(x)-F(y)\|\le L\|x-y\|\quad(x,y\in C),
$$

其中 $L>0$。称其分别为单调性和 Lipschitz 条件。求 $x_*\in C$ 使

$$
\langle F(x_*),z-x_*\rangle\ge0\qquad(z\in C).
$$

假设至少有一个解。利用欧式投影 $P_C$ 的特征式，变分不等式等价于 $x_*=P_C(x_*-\gamma F(x_*))$，任意 $\gamma>0$ 均成立。

取常步长 $0<\gamma<1/L$，从 $x^0\in C$ 开始定义

$$
y^k=P_C(x^k-\gamma F(x^k)),\qquad
x^{k+1}=P_C(x^k-\gamma F(y^k)).
$$

注意第二步仍以 $x^k$ 为起点，不是从 $y^k$ 再走一次普通前向步。两点均在 $C$ 中，$F$ 无需在 $C$ 外定义。

## 87.2 核心距离不等式

一步记 $x=x^k,y=y^k,x^+=x^{k+1}$。对任意比较点 $z\in C$，第二次投影的特征式给

$$
\|x^+-z\|^2\le\|x-z\|^2-\|x-x^+\|^2-2\gamma\langle F(y),x^+-z\rangle.
$$

把 $\|x-x^+\|^2$ 展开为 $\|x-y\|^2+\|x^+-y\|^2-2\langle x-y,x^+-y\rangle$。第一次投影给 $\langle x-y-\gamma F(x),x^+-y\rangle\le0$，因为 $x^+\in C$。代入得

$$
\begin{aligned}
\|x^+-z\|^2\le{}&\|x-z\|^2-\|x-y\|^2-\|x^+-y\|^2\\
&+2\gamma\langle F(x)-F(y),x^+-y\rangle
-2\gamma\langle F(y),y-z\rangle .
\end{aligned}
$$

由 Lipschitz 界和 $2ab\le a^2+b^2$，令 $c=1-\gamma L>0$，得到核心不等式

$$
\boxed{
\|x^+-z\|^2
\le\|x-z\|^2-c(\|x-y\|^2+\|x^+-y\|^2)
-2\gamma\langle F(y),y-z\rangle .
}
$$

取解 $z=x_*$ 时，最后内积利用单调性和解的变分不等式非负。所以这是关于解集的 Fejér 距离不等式。任意比较点的版本还保留了可用于遍历差的内积项。

## 87.3 收敛与有限步残差

固定任一解 $x_*$，距离非增，故 $x^k$ 有界。累加核心不等式知 $\sum_k\|x^k-y^k\|^2<\infty$ 且 $\sum_k\|x^{k+1}-y^k\|^2<\infty$。特别两种差均趋零。有限维下存在收敛子列 $x^{k_j}\to\bar x$，因 $y^{k_j}-x^{k_j}\to0$ 也有 $y^{k_j}\to\bar x$。投影和 $F$ 连续，令极限进入第一步，得 $\bar x=P_C(\bar x-\gamma F(\bar x))$，即解。对该解的 Fejér 距离非增且存在趋零子列，故全序列收敛至它。

对有限步数 $N\ge1$，

$$
\min_{0\le k<N}\|x^k-y^k\|\le\frac{\|x^0-x_*\|}{\sqrt{cN}}.
$$

无一般单调性证据时，这是最优步（最小残差）界，并非指定最后一步的同阶界。另因第一步投影，取法锥定义 $N_C(y)=\{a:\langle a,z-y\rangle\le0,\ \forall z\in C\}$，有

$$
v^k=\frac{x^k-y^k}\gamma+F(y^k)-F(x^k)\in F(y^k)+N_C(y^k),
\qquad \|v^k\|\le(\gamma^{-1}+L)\|x^k-y^k\|.
$$

因此残差不仅控制固定点差，还给真实算子包含的可验证误差。

## 87.4 遍历 Minty 差与强单调速率

核心不等式对任何 $z\in C$ 成立，且单调性给 $\langle F(z),y-z\rangle\le\langle F(y),y-z\rangle$。累加并令 $\bar y_N=N^{-1}\sum_{k=0}^{N-1}y^k\in C$，可得

$$
\langle F(z),\bar y_N-z\rangle\le\frac{\|x^0-z\|^2}{2\gamma N}.
$$

故对任意非空有界比较集合 $D\subseteq C$，

$$
\sup_{z\in D}\langle F(z),\bar y_N-z\rangle
\le (2\gamma N)^{-1}\sup_{z\in D}\|x^0-z\|^2.
$$

这是限制比较集合的 Minty 差界；若 $D=C$ 无界，右端可能无穷，不能依此断言全局差有限。在 $D=C$ 有界时此差非负，因为可取 $z=\bar y_N$。若再假设 $F$ 为 $\mu$-强单调（$\mu>0$），即单调内积至少为 $\mu\|x-y\|^2$，则解唯一，且 $\langle F(y),y-x_*\rangle\ge\mu\|y-x_*\|^2$。所以

$$
\|x^+-x_*\|^2\le \|x-x_*\|^2-c\|x-y\|^2-2\gamma\mu\|y-x_*\|^2
\le (1-\tfrac12\min(c,2\gamma\mu))\|x-x_*\|^2
$$

最后由 $\|x-x_*\|^2\le2\|x-y\|^2+2\|y-x_*\|^2$ 得出。故有线性距离收敛，但此常数只是一条一般充分界。

## 习题

<div data-mb-exercise="ch87-ex01">

设 $C=\mathbb R^2$，$F(x)=Jx$ 且 $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。证明单次前向步对任意 $\gamma>0$ 扩张，而额外梯度法当 $0<\gamma<1$ 时收缩，并求精确收缩率。

</div>
<div data-mb-exercise="ch87-ex02">

从 Euclid 投影特征不等式详细推导第87.2节的核心不等式，明确两次投影分别在哪个位置使用。

</div>
<div data-mb-exercise="ch87-ex03">

若 $L=2,\gamma=1/4$，且初始点到某解的距离不超过3，求前 $N$ 步中包含残差 $\|v^k\|$ 的最小上界。

</div>
<div data-mb-exercise="ch87-ex04">

若 $C=[-2,2]$、$F(x)=x$，从 $x^0=1$ 取 $\gamma=1/2$，求 $y^k$ 与 $x^k$ 的精确趋近率，并与强单调充分界比较。

</div>
<div data-mb-exercise="ch87-ex05">

证明 Minty 形式 $\langle F(z),x-z\rangle\le0$ 对所有 $z\in C$ 的点 $x$（请核对符号）如何与原变分不等式对应；改写成正确形式并证明等价。

</div>

[本章习题解答](SOLUTIONS.md#第八十七章)
