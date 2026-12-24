# 第九十二章 无回溯自适应 FBF 的步长比扰动与全程残差预算

第91章每轮都要用实际两点差检验步长，拒绝后重新近端求解。若映射或近端评价代价很高，也可以先使用当前步长完成一次更新，再用这两个已有映射值调整下一轮步长。本章研究这种递减自适应 FBF。与回溯法不同，它不保证每一步 Fejér 下降；因此必须精确控制超出安全步长的累计扰动，而不能直接沿用固定安全步长的证明。

## 92.1 使用下一步斜率的算法

设 $f$ 为恰当下半连续凸函数，$B:\mathbb R^d\to\mathbb R^d$ 为单调、全局 $L$-Lipschitz 映射，$L>0$（其值不需要提供给算法），且存在解 $x_*$ 满足 $0\in\partial f(x_*)+B(x_*)$。固定 $\gamma_0>0,\theta\in(0,1)$，从任意 $x^0$ 开始，执行

$$
y^k=\operatorname{prox}_{\gamma_k f}(x^k-\gamma_k B(x^k)),\qquad
x^{k+1}=y^k-\gamma_k(B(y^k)-B(x^k)).
$$

记 $d^k=x^k-y^k,\ b^k=B(y^k)-B(x^k)$。若 $b^k\ne0$，置

$$
\gamma_{k+1}=\min\left(\gamma_k,\frac{\theta\|d^k\|}{\|b^k\|}\right),
$$

若 $b^k=0$，置 $\gamma_{k+1}=\gamma_k$。若 $d^k=0$，则已找到解，可终止。所有更新只需一次近端运算和两次映射评价，不反复尝试步长。

由 Lipschitz 条件，$\theta\|d^k\|/\|b^k\|\ge\theta/L$，所以步长非增且统一下界为

$$
\underline\gamma=\min(\gamma_0,\theta/L)>0.
$$

特别 $\gamma_k\to\gamma_\infty>0$。定义单步比 $r_k=\gamma_k/\gamma_{k+1}\ge1$、全局比上界 $R=\gamma_0/\underline\gamma\ge1$，则 $r_k\to1$，且

$$
\gamma_k\|b^k\|\le\theta r_k\|d^k\|.
$$

与第91章的即时验收不同，上式多出一个 $r_k$；初始步骤有可能使 $\theta r_k>1$。

## 92.2 步长比的可和扰动

由步长比的望远镜乘积（$R\ge1$），

$$
\sum_{k=0}^{N-1}\log r_k=\log(\gamma_0/\gamma_N)\le\log R .
$$

对 $1\le r\le R$，有 $r^2-1=e^{2\log r}-1\le2R^2\log r$，可直接由实指数函数的平均值定理得到。因此

$$
\boxed{\sum_{k=0}^\infty (r_k^2-1)\le A:=2R^2\log R<\infty.}
$$

当初始步长已经不大于 $\theta/L$，$R=1,A=0$，这一扰动消失。

真实包含残差仍为

$$
v^k=d^k/\gamma_k+b^k\in\partial f(y^k)+B(y^k),\qquad
x^k-x^{k+1}=\gamma_k v^k .
$$

由第88.2节距离恒等式、在解处的单调性及前一节斜率控制，设 $\delta=1-\theta^2>0$，得到

$$
\|x^{k+1}-x_*\|^2+\delta\|d^k\|^2
\le\|x^k-x_*\|^2+\theta^2(r_k^2-1)\|d^k\|^2 .
$$

这是一条含非负扰动的下降式。为控制右端，先利用解固定点以及近端非扩张性：

$$
\|y^k-x_*\|\le(1+\gamma_0 L)\|x^k-x_*\|,\qquad
\|d^k\|\le C_0\|x^k-x_*\|,\quad C_0=2+\gamma_0L.
$$

这依赖全局 Lipschitz 条件；在没有即时检验的本算法中，不能不加证明地换成局部 Lipschitz 假设。

## 92.3 全程有界性、残差及收敛

**定理（无回溯自适应 FBF 的全序列收敛）。** 在上述假设下，全部 $x^k,y^k$ 收敛至同一包含解，并且有预算

$$
M=\|x^0-x_*\|^2\exp(\theta^2 C_0^2 A),\qquad
Q=\frac{\|x^0-x_*\|^2+\theta^2 C_0^2 M A}{1-\theta^2},
$$

使所有 $\|x^k-x_*\|^2\le M$ 且 $\sum_{k\ge0}\|d^k\|^2\le Q$。

**证明。** 将 $\|d^k\|\le C_0\|x^k-x_*\|$ 代入扰动下降式并删去非负左项，得

$$
\|x^{k+1}-x_*\|^2
\le[1+\theta^2 C_0^2(r_k^2-1)]\|x^k-x_*\|^2 .
$$

迭代此不等式并利用 $1+t\le e^t$ 及步长比总预算，可得 $\|x^k-x_*\|^2\le M$。再回到含差分项的下降式，右端扰动至多 $\theta^2 C_0^2 M(r_k^2-1)$。求和并删去非负的末次距离平方，得 $\sum\|d^k\|^2\le Q$。

所以 $d^k\to0$，且

$$
\|v^k\|\le(\underline\gamma^{-1}+L)\|d^k\|\longrightarrow0 .
$$

由有界性存在 $x^{k_j}\to z$ 的子列，$y^{k_j}\to z$。由 $v^{k_j}-B(y^{k_j})\in\partial f(y^{k_j})$ 及闭图性，$z$ 为解。对这个解也可使用含扰动的距离不等式，且已有 $\sup_k\|d^k\|^2\le C_0^2 M$，于是

$$
\|x^{k+1}-z\|^2\le\|x^k-z\|^2+\theta^2 C_0^2 M(r_k^2-1).
$$

加上从 $k$ 开始的可和尾部 $\theta^2 C_0^2 M\sum_{j=k}^\infty(r_j^2-1)$，得到一个非负单调不增序列。它在所选子列上趋零，所以全序列趋零，从而 $x^k\to z$、$y^k\to z$。这证明了在初始步长过大且早期迭代可能不下降的情况下，有限累计扰动预算仍能保证全局收敛。

此外前 $N$ 步至少一个真实残差满足

$$
\min_{0\le k<N}\|v^k\|
\le(\underline\gamma^{-1}+L)\sqrt{Q/N}.
$$

这个界计入从第一步开始的全部残差，并非只对足够迟的安全迭代成立。

## 92.4 加权遍历间隙与渐近强单调率

对任意比较点 $z\in\operatorname{dom}f$，仍有 $G(y;z)=f(y)-f(z)+\langle B(z),y-z\rangle\le\langle v,y-z\rangle$。由真实残差恒等式及自适应斜率界，

$$
2\gamma_k G(y^k;z)\le
\|x^k-z\|^2-\|x^{k+1}-z\|^2-\delta\|d^k\|^2+
\theta^2(r_k^2-1)\|d^k\|^2.
$$

对 $k$ 求和、利用 $Q,M,A$ 预算，并定义 $\bar y_N=(\sum_{k<N}\gamma_k y^k)/\sum_{k<N}\gamma_k$，由凸性得到

$$
G(\bar y_N;z)\le
\frac{\|x^0-z\|^2+\theta^2C_0^2M A}{2\sum_{k<N}\gamma_k}
\le\frac{\|x^0-z\|^2+\theta^2C_0^2M A}{2N\underline\gamma}.
$$

这给任意有界比较域上的 $O(1/N)$ 遍历差，显式保留了所有因下一轮迟一步调步长而产生的扰动常数。

若复合算子 $\partial f+B$ 为 $\mu$-强单调，则平方距离恒等式的左侧内积至少为 $\mu\|y^k-x_*\|^2$，所以可加上相应负项。由于 $r_k\to1$，对充分大 $k$ 有 $1-\theta^2r_k^2\ge\delta/2$。于是这些轮次满足

$$
\begin{aligned}
\|x^{k+1}-x_*\|^2
&\le\|x^k-x_*\|^2-\tfrac\delta2\|d^k\|^2-2\underline\gamma\mu\|y^k-x_*\|^2\\
&\le\left(1-\tfrac12\min(\delta/2,2\underline\gamma\mu)\right)\|x^k-x_*\|^2 .
\end{aligned}
$$

故从某有限轮次开始，距离平方几何收敛。早期步骤可受全程指数预算控制而无需强制它们单调下降。这说明即时回溯与迟一步自适应各有取舍：前者每轮验收可直接保证距离下降，后者减少重复计算但允许有限的前期波动。

## 习题

<div data-mb-exercise="ch92-ex01">

证明自适应步长统一下界及 $\gamma_k\to\gamma_\infty>0,r_k\to1$。进一步由望远镜和证明 $\sum (r_k^2-1)$ 的显式 $A$ 预算。

</div>
<div data-mb-exercise="ch92-ex02">

取 $f=0,B(x)=Lx$（$L>0$），初始 $\gamma_0L>1$。算出第一步的实际更新因子，并说明为何算法随后可以恢复安全步长，尽管第一步未必下降。

</div>
<div data-mb-exercise="ch92-ex03">

详细推导 $M,Q$ 预算，解释为什么先证明有界性、再累加差分平方，而不能直接将未知大小的 $(r_k^2-1)\|d^k\|^2$ 宣称为可和。

</div>
<div data-mb-exercise="ch92-ex04">

证明使用自适应步长时加权平均的间隙界，并说明当 $\gamma_0\le\theta/L$ 时如何化简。

</div>
<div data-mb-exercise="ch92-ex05">

若 $\theta=1/2$、$L=3$、$\gamma_0=1$、复合强单调常数为 $\mu=1$，计算 $\underline\gamma,R,A$ 及最终阶段保证的距离平方收敛因子。

</div>

[本章习题解答](SOLUTIONS.md#第九十二章)
