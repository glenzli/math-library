# 第八十八章 Theta 倍换、Jacobi 四次恒等式与模 λ 函数

第78、79章构造了 Jacobi theta 函数的三重积和 Poisson 变换，第86章证明模不变量 $j$ 完整地区分了全模群的轨道。现在引入携带更细信息的模函数 $\lambda$：它由两个 theta 常数的四次幂比构成，在全模群下不是不变量，而是按有限个 Möbius 变换变化。本章从格点奇偶分组直接证明其核心 theta 恒等式，计算两个模变换生成元的作用，并由 Fourier 首项严格建立 $\lambda$ 与 $j$ 的有理关系。

## 88.1 Theta 常数及无零性

令 $\tau\in\mathbb H$，$q=e^{\pi i\tau}$（本章的 nome 是半周期指数，与模 $j$ 通常用的 $Q_0=e^{2\pi i\tau}=q^2$ 区分）。定义

$$
\begin{aligned}
\theta_2(\tau)&=\sum_{n\in\mathbb Z}e^{\pi i\tau(n+1/2)^2},\\
\theta_3(\tau)&=\sum_{n\in\mathbb Z}e^{\pi i\tau n^2},\\
\theta_4(\tau)&=\sum_{n\in\mathbb Z}(-1)^n e^{\pi i\tau n^2}.
\end{aligned}
$$

这些级数在上半平面的紧子集绝对一致收敛，因为虚部有正下界，由高斯衰减即得。因此三个函数全纯，且由第78章三重积的具体代入得到

$$
\begin{aligned}
\theta_2(\tau)&=2e^{\pi i\tau/4}\prod_{n\ge1}(1-q^{2n})(1+q^{2n})^2,\\
\theta_3(\tau)&=\prod_{n\ge1}(1-q^{2n})(1+q^{2n-1})^2,\\
\theta_4(\tau)&=\prod_{n\ge1}(1-q^{2n})(1-q^{2n-1})^2.
\end{aligned}
$$

每个因子均非零且产品的因子偏离1的级数绝对可和，所以这些乘积全非零；例如对充分晚的因子使用 $\log(1+u)$ 的绝对收敛级数，从而尾积为一个有限指数且非零。这里记 $\theta_2$ 的 $q^{1/4}$ 为明确的 $e^{\pi i\tau/4}$，不把它当作任意四次根。

## 88.2 格点奇偶分组与倍换公式

将 $\theta_3(\tau)^2$ 的两层级数展开，对整数 $n,m$ 先令 $u=n+m,v=n-m$。这给原整数对和满足 $u\equiv v\pmod2$ 的整数对之间的一一对应，且

$$
n^2+m^2=(u^2+v^2)/2.
$$

若两者均偶，写 $u=2r,v=2s$，所得和为 $\theta_3(2\tau)^2$；若均奇，写 $u=2r+1,v=2s+1$，所得和为 $\theta_2(2\tau)^2$。因此

$$
\theta_3(\tau)^2=\theta_3(2\tau)^2+\theta_2(2\tau)^2.
$$

对于 $\theta_4(\tau)^2$，相同分组带来额外符号 $(-1)^{n+m}=(-1)^u$；偶组符号正、奇组负，所以

$$
\theta_4(\tau)^2=\theta_3(2\tau)^2-\theta_2(2\tau)^2.
$$

再对 $\theta_2(\tau)^2$ 的两个半整数令 $u=n+m+1,v=n-m$。此时 $u,v$ 奇偶相反，且 $(n+1/2)^2+(m+1/2)^2=(u^2+v^2)/2$。一奇一偶共两种，分别贡献相同乘积 $\theta_2(2\tau)\theta_3(2\tau)$，故

$$
\theta_2(\tau)^2=2\theta_2(2\tau)\theta_3(2\tau).
$$

以上所有重排由绝对收敛许可。令 $X=\theta_3(2\tau)^2,Y=\theta_2(2\tau)^2$，三个公式的平方给出

$$
\boxed{\theta_3(\tau)^4=\theta_2(\tau)^4+\theta_4(\tau)^4}
$$

因为 $(X+Y)^2-(X-Y)^2=4XY$。这就是 Jacobi theta 常数的四次恒等式。

## 88.3 模变换生成元的作用

对平移 $T:\tau\mapsto\tau+1$，级数逐项给

$$
\theta_3(\tau+1)=\theta_4(\tau),\quad
\theta_4(\tau+1)=\theta_3(\tau),\quad
\theta_2(\tau+1)=e^{\pi i/4}\theta_2(\tau).
$$

其中第三式使用 $(n+1/2)^2=n(n+1)+1/4$ 且 $n(n+1)$ 为偶数。对 $S:\tau\mapsto-1/\tau$，第79章在纯虚正轴上的 Poisson 公式给三个常数变换；两边都是上半平面全纯函数，因此由恒等定理推广到全部 $\tau$：

$$
\begin{aligned}
\theta_3(-1/\tau)&=(-i\tau)^{1/2}\theta_3(\tau),\\
\theta_2(-1/\tau)&=(-i\tau)^{1/2}\theta_4(\tau),\\
\theta_4(-1/\tau)&=(-i\tau)^{1/2}\theta_2(\tau).
\end{aligned}
$$

平方根取右半平面上的主分支，纯虚正轴 $\tau=it$ 时为 $\sqrt t>0$，故与第79章的实公式相容。

定义模 lambda 函数

$$
\lambda(\tau)=\frac{\theta_2(\tau)^4}{\theta_3(\tau)^4}.
$$

由无零性及四次恒等式，$\lambda$ 全纯、不取0也不取1，并有 $1-\lambda=\theta_4^4/\theta_3^4$。代入变换公式，

$$
\boxed{
\lambda(-1/\tau)=1-\lambda(\tau),\qquad
\lambda(\tau+1)=\frac{\lambda(\tau)}{\lambda(\tau)-1}.}
$$

两个 Möbius 变换都是对球面上 $\{0,1,\infty\}$ 的置换：第一个交换0、1，第二个交换1、无穷远，分别固定第三点。它们生成这三个点的全部六种置换，而且每个置换至多对应一个 Möbius 变换（固定三个不同点的 Möbius 变换恒等）。因此全模群对 $\lambda$ 的作用只可能有六种。

## 88.4 与模 j 的有理关系

定义有理函数

$$
J_0(z)=256\frac{(1-z+z^2)^3}{z^2(1-z)^2}.
$$

直接计算 $J_0(1-z)=J_0(z)$，并对 $u=z/(z-1)$ 有

$$
1-u+u^2=\frac{z^2-z+1}{(z-1)^2},\qquad
u^2(1-u)^2=\frac{z^2}{(z-1)^4},
$$

从而 $J_0(u)=J_0(z)$。因此 $J_0(\lambda(\tau))$ 在 $S,T$ 下不变。它们生成整数全模群的有效作用（由 Euclidean 算法对整数矩阵消元），故该复合函数是全模群不变量。因为 $\lambda$ 避开 $0,1,\infty$，它在 $\mathbb H$ 全纯。

检查尖点 Laurent 首项。theta 级数给 $q\to0$ 时

$$
\theta_3(\tau)=1+2q+O(q^4),\qquad
\theta_2(\tau)=2e^{\pi i\tau/4}(1+q^2+O(q^6)).
$$

四次幂后取比，

$$
\lambda(\tau)=16q-128q^2+704q^3+O(q^4).
$$

在 $z\to0$ 处，展开

$$
J_0(z)=256z^{-2}-256z^{-1}+768+O(z).
$$

由 $\lambda=16q(1-8q+44q^2+O(q^3))$ 得

$$
\lambda^{-1}=(16q)^{-1}(1+8q+20q^2+O(q^3)),\qquad
\lambda^{-2}=(256q^2)^{-1}(1+16q+104q^2+O(q^3)).
$$

代入 $J_0$，$q^{-1}$ 项消去，常数为 $104-128+768=744$，故

$$
J_0(\lambda(\tau))=q^{-2}+744+O(q).
$$

由于 $T$ 不变性使其为 $Q_0=q^2$ 的单值 Laurent 函数，只有偶次 $q$ 幂，所以余项实际上是 $O(Q_0)$。第83章的模不变量同样满足 $j=Q_0^{-1}+744+O(Q_0)$。两者作差在 $\mathbb H$ 全纯且尖点全纯、常数项零。由第84章的权零全纯空间只有常数，此差必恒为零。得到

$$
\boxed{
j(\tau)=256\,\frac{(1-\lambda(\tau)+\lambda(\tau)^2)^3}
{\lambda(\tau)^2(1-\lambda(\tau))^2}.}
$$

这一证明不需要预先假设 $\lambda$ 参数化某个模曲线；只用 theta 级数的变换、乘积无零性与已经证明的全模群函数唯一性。

## 88.5 倍换对 λ 的作用

第88.2节的等式还产生实轴（纯虚 $\tau$）上可直接使用的倍换关系。令 $\tau=it,t>0$，theta 常数均为实正（由乘积表示），同样 $0<\lambda(it)<1$。记 $u=\sqrt{\lambda(2it)}=\theta_2(2it)^2/\theta_3(2it)^2>0$。则

$$
\lambda(it)=\frac{4u}{(1+u)^2}.
$$

反解时利用 $u<1$（由四次恒等式），于是

$$
u=\frac{1-\sqrt{1-\lambda(it)}}{1+\sqrt{1-\lambda(it)}},
\qquad
\lambda(2it)=\left(
\frac{1-\sqrt{1-\lambda(it)}}{1+\sqrt{1-\lambda(it)}}\right)^2.
$$

对于一般复参数，可以直接在 theta 常数比的全纯表达中使用倍换公式，不能不加说明地把实正平方根换成任意复平方根；上述纯虚参数公式没有分支歧义。

## 习题

<div data-mb-exercise="ch88-ex01">

用两层绝对收敛级数的奇偶变换严格证明三条倍换等式，并推出 Jacobi 四次恒等式。

</div>
<div data-mb-exercise="ch88-ex02">

从级数验证 $T$ 变换三条公式，并说明从正虚轴的 Poisson 倒数变换推广到全上半平面时如何选择平方根。导出 $\lambda$ 的两个变换。

</div>
<div data-mb-exercise="ch88-ex03">

证明 $J_0(z)$ 在两种 Möbius 变换下不变，并独立展开 $\lambda$ 的前3个 $q$ 系数以验证 $J_0(\lambda)$ 的尖点常数744。

</div>
<div data-mb-exercise="ch88-ex04">

利用 $S$ 固定点 $i$ 求 $\lambda(i),j(i)$ 的精确值。再次解释为什么无须使用模曲线分类即可建立 $j=J_0(\lambda)$。

</div>
<div data-mb-exercise="ch88-ex05">

证明纯虚参数的模 $\lambda$ 倍换关系，并由 $\lambda(i)$ 求 $\lambda(2i)$。

</div>

[本章习题解答](SOLUTIONS.md#第八十八章)
