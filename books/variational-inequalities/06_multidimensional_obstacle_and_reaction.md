# 第六章　障碍托住一张膜时，反力到底在哪里

第四章的一根弦可以用凹上界来描写。换成一张有两个空间方向的膜后，逐点凹性不再是合适的方程。仍能留下的是能量最小、约束只挡住向下的运动、离开障碍处继续满足原方程。关键在于定义「反力」时先不假定它是连续函数，才能在比较两个膜形及检查接触区时不偷偷增加正则性。

## 6.1 把约束看成一个闭凸集合

取有界 Lipschitz 区域 $\Omega\subset\mathbb R^d$，障碍 $\psi\in H_0^1(\Omega)$、载荷 $f\in L^2(\Omega)$。使用 Sobolev 空间的零边界迹约定和 Poincaré 不等式 $\|w\|_2\le C_P\|\nabla w\|_2$。所有函数不等式默认是几乎处处成立，不把一个等价类未经说明地当成连续函数。**定义 6.1（弱障碍问题）。** 令
$$
\mathcal K=\{v\in H_0^1(\Omega):v\ge\psi\},\qquad
E(v)=\frac12\int_\Omega|\nabla v|^2-\int_\Omega f v.
$$
找 $u\in\mathcal K$ 使 $E(u)$ 达到最小。约定
$$
\mathfrak a(v,w)=\int_\Omega\nabla v\cdot\nabla w,\qquad
(f,w)=\int_\Omega f w.
$$
用 $\|\nabla v\|_2$ 衡量能量误差。这已由 Poincaré 不等式成为 $H_0^1$ 上与通常范数等价的 Hilbert 范数。

**定理 6.2（存在唯一与变分不等式）。** 定义 6.1 有唯一解；它等价于
$$
u\in\mathcal K,\qquad
\mathfrak a(u,v-u)\ge(f,v-u)\quad\text{对每个 }v\in\mathcal K .
\tag{6.1}
$$

**证明。** $\psi$ 本身可行，因此 $\mathcal K$ 非空；凸性逐点显然。若 $v_j$ 在 $H_0^1$ 收敛到 $v$，则在 $L^2$ 收敛；由 $s\mapsto s_+$ 的 Lipschitz 性，$\|(\psi-v)_+\|_2\le\|v-v_j\|_2\to0$，所以 $\mathcal K$ 闭。由 Riesz 表示定理，存在 $z\in H_0^1$ 满足 $\mathfrak a(z,w)=(f,w)$（$w\in H_0^1$）；于是 $E(v)=\tfrac12\|\nabla(v-z)\|_2^2-\tfrac12\|\nabla z\|_2^2$。这就是在 Hilbert 空间中向非空闭凸集投影，故存在唯一。若 $u$ 最小，对可行线段 $u+\theta(v-u)$ 的能量在 $\theta=0+$ 求导便得（6.1）。反过来展开能量差，
$$
E(v)-E(u)=\mathfrak a(u,v-u)-(f,v-u)+\tfrac12\|\nabla(v-u)\|_2^2 ,
$$
所以（6.1）的解确实是唯一最小点。

## 6.2 支撑反力是一个正的泛函

在 $H^{-1}(\Omega)=(H_0^1(\Omega))^\ast$ 中定义反力
$$
\langle\lambda,w\rangle=\mathfrak a(u,w)-(f,w).
$$
它在分布记号下等于 $-\Delta u-f$。**命题 6.3（弱互补条件）。** 存在唯一满足下列条件的 $u,\lambda$：
$$
u\ge\psi,\qquad
-\Delta u=f+\lambda,\qquad
\langle\lambda,w\rangle\ge0\ (w\in H_0^1,\ w\ge0),\qquad
\langle\lambda,u-\psi\rangle=0 .
\tag{6.2}
$$
在 $u,\psi$ 有连续代表的开子域内，若 $u>\psi$，则该处 $-\Delta u=f$（分布意义）。

**证明。** 由（6.1）用 $v=u+w$（$w\ge0$），得反力泛函非负。用 $v=\psi$ 得 $\langle\lambda,u-\psi\rangle\le0$，而 $u-\psi\in H_0^1$ 且非负，故实际上为零。反过来，若（6.2）成立，则
$\langle\lambda,v-u\rangle=\langle\lambda,v-\psi\rangle-\langle\lambda,u-\psi\rangle\ge0$，
即（6.1），所以解唯一。对一扇测试函数 $\phi$，若其紧支撑留在有连续代表且 $u>\psi$ 的开子域内，则 $u-\psi$ 在支撑上有正下界。因此 $u+\epsilon\phi$、$u-\epsilon\phi$ 在 $\epsilon>0$ 足够小时都可行，分别代入（6.1）得 $\langle\lambda,\phi\rangle=0$。

若已经知道 $\lambda$ 由某个非负 $L^2$ 函数表示，则（6.2）的最后一项也写成 $\lambda(u-\psi)=0$ 几乎处处。没有这个额外条件时，应保留泛函配对，不把它当作两个点态函数的乘积。对障碍与非接触开集的经典关系，可与 [Caffarelli 的障碍问题讲义](https://user.math.uzh.ch/ros-oton/Caffarelli-The-obstacle-problem-SNS-1998.pdf) 对照；本章只给弱问题与可核对的例子，并未在一般条件下证明 $u$ 的连续性或自由边界的光滑性。

**例题 6.4（真的产生一段接触区）。** 在单位球 $\Omega=B_1(0)$ 取 $0<R<1$、$\psi=0$，写 $r=|x|$。令
$$
u(x)=(R^2-r^2)_+^2,\qquad
f(x)=4dR^2-4(d+2)\min(r^2,R^2).
$$
在 $r<R$，直接计算 $-\Delta u=4dR^2-4(d+2)r^2=f$。在 $r>R$，$u=0$，而 $f=-8R^2$；取 $\lambda=8R^2\mathbf1_{\{r>R\}}$。由于在 $r=R$ 两侧的 $u$ 和其法向导数都连续，分部积分不会产生额外的面反力。于是 $-\Delta u=f+\lambda$ 在分布意义成立，且 $\lambda\ge0,\lambda u=0$，确为唯一解。这里球内膜悬空，外侧贴住障碍；接触区并不是先写进边界条件的。

## 6.3 抬高障碍或增加向上的载荷

**定理 6.5（比较原理）。** 若 $\psi_1\le\psi_2$、$f_1\le f_2$，则相应解 $u_1\le u_2$。

**证明。** 令 $w=(u_1-u_2)_+\in H_0^1$；Sobolev 截断公式给 $\nabla w=\mathbf1_{\{u_1>u_2\}}\nabla(u_1-u_2)$。在第一个问题中，$u_1-w=\min(u_1,u_2)$ 可行，因为两者都不小于 $\psi_1$；在第二个问题中，$u_2+w=\max(u_1,u_2)$ 可行。分别代入（6.1）得到 $\mathfrak a(u_1,w)\le(f_1,w)$ 与 $\mathfrak a(u_2,w)\ge(f_2,w)$。作差便有
$$
\|\nabla w\|_2^2=\mathfrak a(u_1-u_2,w)\le(f_1-f_2,w)\le0 .
$$
所以 $w=0$。证明只比较两套约束与载荷，不需要先知道哪一块区域会接触。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　在 $\Omega=B_1(0)$ 上令 $\psi(x)=1-|x|^2$、$f(x)=F$ 为实常数。求弱障碍解与反力，并分别指出 $F<2d$、$F=2d$、$F>2d$ 时接触区与反力的关系。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　令 $u_1,u_2$ 对应同一障碍、不同载荷 $f_1,f_2$。不假设载荷大小有序，证明
$$
\|\nabla(u_1-u_2)\|_2\le C_P\|f_1-f_2\|_2.
$$

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　在单位球取 $\psi=(1-|x|^2)^2$、$f=0$。用非负测试函数证明 $u=\psi$ 不是弱障碍解。这里障碍虽处处非负且边界为零，为什么仍不能直接把它当成解？

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　在例题 6.4 的同一单位球，改取候选 $\widetilde u=(R^2-r^2)_+$，障碍仍为零。算出 $-\Delta\widetilde u$ 的球面项，并证明它不可能是任何 $f\in L^2(\Omega)$ 下的弱障碍解。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　设 $v\in H^1(\Omega)$ 的边界迹非负，$v\ge\psi$，且 $\mathfrak a(v,w)\ge(f,w)$ 对每个非负 $w\in H_0^1$ 成立。证明 $u\le v$，即弱障碍解是这样的超解中最小的一个。可取 $w=(u-v)_+$，并用 $u-w$ 检验（6.1）。

</div>
