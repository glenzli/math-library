# 第三十六章　临界方程有没有解，有时得先看边界朝哪边

前两章里，把一个解的形状挤得越来越小，临界能量却没有变。这可以造成紧性丢失，但还不是方程无解的理由。现在看同一个临界方程放在有限区域里：压缩试探函数可以留在内部，真正解的伸缩变化却会碰到边界。把这笔账写出来，就会出现一个只有外法向和边界导数参与的项。在球或者星形区域里，它的符号被几何固定；在带洞区域里则未必如此。

## 36.1 用伸缩方向乘方程

设 $\Omega\subset\mathbb R^n$ 为有界 $C^2$ 区域，$n\ge3$。在本章仅讨论 $u\in C^2(\overline\Omega)$ 的经典 Dirichlet 解
$$
 -\Delta u=f(x,u)\quad\text{于 }\Omega,\qquad
 u=0\quad\text{于 }\partial\Omega.
$$
设 $f$ 对全部变量连续可微，令 $F(x,s)=\int_0^s f(x,\tau)\,d\tau$。用 $\nabla_x F(x,s)$ 表示固定第二变量的偏导，和代入 $s=u(x)$ 之后的全梯度区分。$\nu$ 是区域的单位外法向。

**定理 36.1（Pohozaev 恒等式）。** 对任意 $c\in\mathbb R^n$，置 $X=x-c$，则
$$
 \frac12\int_{\partial\Omega}(X\cdot\nu)(\partial_\nu u)^2\,dS
 =n\int_\Omega F(x,u)\,dx+\int_\Omega X\cdot\nabla_xF(x,u)\,dx
       -\frac{n-2}{2}\int_\Omega|\nabla u|^2\,dx.
 \tag{36.1}
$$
另有能量恒等式 $\int_\Omega|\nabla u|^2=\int_\Omega u f(x,u)$。

**证明。** 设
$$
 Z=(X\cdot\nabla u)\nabla u-\tfrac12X|\nabla u|^2.
$$
展开散度，$\nabla(X\cdot\nabla u)=\nabla u+D^2u\,X$；含 Hessian 的两项抵消，于是
$$
 \operatorname{div} Z=(X\cdot\nabla u)\Delta u-\tfrac{n-2}{2}|\nabla u|^2.
$$
由方程和链式法则，第一项是 $-X\cdot\nabla(F(x,u(x)))+X\cdot\nabla_xF(x,u)$。把全梯度与 $\operatorname{div}(XF(x,u(x)))$ 配对，得 $\operatorname{div}(Z+XF)$ 的积分就是 (36.1) 右边。边界上 $F(x,u)=F(x,0)=0$，零迹的切向导数全为零，故 $\nabla u=(\partial_\nu u)\nu$；代入 $Z\cdot\nu$ 正好得到左侧。能量式则将原方程乘 $u$ 后分部积分。$\square$

体能量和边界通量来自不同乘子。只对解的能量做形式上的缩放，若忘记缩放后的解不再满足原边界条件，就会漏掉 (36.1) 的左边。因此这里先在固定区域上算散度。

## 36.2 临界指数正好消掉内部项

取 $f(x,s)=|s|^{q-2}s$，其中 $q>2$。记 $q_*=2n/(n-2)$，即[第三十四章](34_critical_sobolev_bubbles_and_loss_of_compactness.md)的临界 Sobolev 指数。由能量式将 (36.1) 化为
$$
 \frac12\int_{\partial\Omega}(X\cdot\nu)(\partial_\nu u)^2\,dS
 =\left(\frac{n}{q}-\frac{n-2}{2}\right)\int_\Omega |u|^q\,dx.
 \tag{36.2}
$$
若 $\Omega$ 关于 $c$ 星形且边界光滑，则 $X\cdot\nu\ge0$；以下结论其实只需此法向条件。超临界 $q>q_*$ 时，右边对任意非零解都严格为负，所以连变号经典解也不可能。临界 $q=q_*$ 时右边为零，要进一步证明正解不可能，还需用到法向导数不能在所有有效边界上消失。

具体来说，若 $u>0$ 且 $-\Delta u=u^{q_*-1}>0$，任取边界点 $x_0$，用一个相切内球 $B(y,R)$。在 $R/2\le|x-y|\le R$ 的环上，取调和障碍
$$
 h(x)=\eta\big(|x-y|^{2-n}-R^{2-n}\big),
$$
$\eta>0$ 足够小使 $h\le u$ 于内球面；外球面上 $h=0\le u$。因 $u-h$ 超调和，最小值原理给 $u\ge h$。沿 $x_0$ 处的内法线取差商，利用 $r$ 的外向导数是 $1$，得 $\partial_\nu u(x_0)\le\eta(2-n)R^{1-n}<0$。另一方面 $\int_{\partial\Omega}X\cdot\nu\,dS=n|\Omega|>0$，所以至少有一块开边界片满足 $X\cdot\nu>0$。左边严格为正，与 (36.2) 矛盾。本章没有把这个正解证明自动推广给临界变号解，因为障碍比较用到了 $u$ 的正性。

## 36.3 低阶项怎样打破这个阻碍

取 $f(x,s)=\lambda s+a(x)|s|^{q_*-2}s$，其中 $\lambda\in\mathbb R$，$a$ 连续可微。将能量式代入得
$$
 \frac12\int_{\partial\Omega}(X\cdot\nu)(\partial_\nu u)^2\,dS
 =\lambda\int_\Omega u^2\,dx+
       \frac1{q_*}\int_\Omega (X\cdot\nabla a)|u|^{q_*}\,dx.
 \tag{36.3}
$$
临界幂的齐次部分仍抵消；保留下来的只有低阶项和系数随伸缩的变化。例如 $a=1$ 时 $\lambda<0$ 与左边符号不合，$\lambda=0$ 又回到刚证的正解排除。另一方面，若 $\lambda\ge\lambda_1$（第一 Dirichlet 特征值）也不可能有正解：取非负的一阶特征函数 $\phi_1$，由两边分部积分得到
$$
 (\lambda_1-\lambda)\int_\Omega u\phi_1\,dx
     =\int_\Omega u^{q_*-1}\phi_1\,dx>0.
$$
这里可由[变分刻画](13_compact_elliptic_resolvent_and_minmax.md)取第一特征函数非负：把极小化的特征函数换成绝对值，Rayleigh 商不变，再用极小条件得其弱特征方程。它非零，乘以严格正的 $u$ 即给上式正号。可见在星形区域，$0<\lambda<\lambda_1$ 是此问题正解的必要条件；不应把这个区间直接读成任意维数和区域上的充分条件。

原恒等式见 [Pohozaev 的 Dirichlet 非线性特征函数论文](https://www.mathnet.ru/php/archive.phtml?jrnid=dan&option_lang=eng&paperid=31757&wshow=paper)；加低阶项的临界存在问题可从 [Brézis–Nirenberg 原论文](https://sites.math.rutgers.edu/~brezis/PUBlications/98-journal.pdf)继续阅读。

## 习题

<div data-mb-exercise="ch36-ex01">

**36.1　用球的扭转函数检查符号。** 在 $B(0,R)$ 上取 $u=(R^2-|x|^2)/(2n)$。验证 $-\Delta u=1$，并用 $\omega_n=|B(0,1)|$ 分别算出 (36.1) 左右两边。

</div>

<div data-mb-exercise="ch36-ex02">

**36.2　超临界反证不要求同号。** 从能量式与 (36.1) 出发，解释在 $X\cdot\nu\ge0$ 的区域上，$f=|u|^{q-2}u$、$q>q_*$ 时为什么没有非零经典解。具体指出在哪一步没有用到 $u\ge0$。

</div>

<div data-mb-exercise="ch36-ex03">

**36.3　径向下降的系数。** 在单位球中设 $\lambda=0$、$a(x)=1-|x|^2$，证明 (36.3) 排除任何非零经典解，且不必使用边界障碍。

</div>

<div data-mb-exercise="ch36-ex04">

**36.4　更换伸缩中心。** 用 (36.1) 在两个中心的差，证明
$$
 \tfrac12\int_{\partial\Omega}\nu(\partial_\nu u)^2\,dS
    =\int_\Omega\nabla_x F(x,u)\,dx.
$$
据此解释当 $f$ 不显含 $x$ 时左侧的平衡条件。

</div>

<div data-mb-exercise="ch36-ex05">

**36.5　上端点用第一模式排除。** 在 (36.3) 对应的方程中改用 $a(x)>0$ 可变系数，证明正解仍必须满足 $\lambda<\lambda_1$，并说明这个结论是否需要星形。

</div>

[本章习题解答](SOLUTIONS.md#第三十六章)
