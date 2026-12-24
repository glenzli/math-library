# 第二十章　圆盘上的脊多项式与 Chebyshev 投影

圆盘内若只有一个多项式亮度，直线积分并不需要把二维系数一个个展开。只要先把各个总次数彼此正交地分开，每一层在所有平行弦上的读数就只有一个固定的横向轮廓；随方向改变的只剩一个系数，可以从圆周上的原多项式值读出。这个现象既给出一套有限角度的精确坐标，也为下一章找出圆盘 Radon 变换的奇异值提供了准备。

## 20.1 弦的平方根长度与次数正交

令 $B=\{x\in\mathbb R^2:|x|<1\}$。沿用[第十八章](18_radon_fourier_slice_and_filtered_backprojection.md)的单位法向 $n_\theta$ 和单位切向 $t_\theta$。将圆盘内的函数在外面补零，记 $b(s)=\sqrt{1-s^2}$（$|s|<1$），则
$$
Rf(\theta,s)=\int_{-b(s)}^{b(s)} f(sn_\theta+u t_\theta)\,du.
$$
角度仍可只取半圈 $0\le\theta<\pi$，偏移 $s$ 有正有负。所有输入多项式都在闭圆盘连续延拓，圆周值指其多项式代表的边界值，不是一般平方可积函数的逐点边界值。

记 $\mathcal P_d$ 为总次数至多 $d$ 的复多项式在圆盘上的限制，$\mathcal P_{-1}=0$；$V_d=\mathcal P_d\ominus\mathcal P_{d-1}$ 表示相对于圆盘面积内积的次数层。多项式若在整个开圆盘恒零，它的各项系数均为零；因此单项式的通常维数计数仍成立， $\dim V_d=d+1$。内积约定对第一个变量线性。

定义第二类 Chebyshev 多项式 $U_d$：$U_0(s)=1,U_1(s)=2s$，以后按 $U_{d+1}=2sU_d-U_{d-1}$ 递推。由三角恒等式或同一递推，有
$$
U_d(\cos t)=\frac{\sin((d+1)t)}{\sin t}\quad(0<t<\pi),\qquad U_d(1)=d+1 .
$$
将 $s=\cos t$ 代入，利用正弦的正交性，得到
$$
\int_{-1}^1 U_d(s)U_e(s)b(s)\,ds=\frac{\pi}{2}\,\mathbf1_{\{d=e\}}.
\tag{20.1}
$$

**命题 20.1（一个次数层，只有一个偏移轮廓）。** 若 $p\in V_d$，则
$$
Rp(\theta,s)=\frac{2}{d+1}b(s)U_d(s)\,p(n_\theta).
\tag{20.2}
$$

**证明。** 在 $(s,u)$ 坐标中，积分单项式 $s^a u^j$。$j$ 为奇数时结果为零，$j$ 为偶数时为 $2s^a b(s)^{j+1}/(j+1)$。除以 $b(s)$ 后是次数不超过 $a+j$ 的多项式，因为 $b(s)^j=(1-s^2)^{j/2}$。因此 $Rp/b$ 至多 $d$ 次。

若 $q$ 是一元次数低于 $d$ 的多项式，$q(x\cdot n_\theta)$ 落在 $\mathcal P_{d-1}$ 内。换成弦坐标并积分，给
$$
\int_{-1}^1 Rp(\theta,s)\overline{q(s)}\,ds
=\int_B p(x)\overline{q(x\cdot n_\theta)}\,dx=0.
$$
因而 $Rp/b$ 在权 $b(s)\,ds$ 的多项式空间中垂直于全部低次项，必为 $U_d$ 的一个倍数。令 $s$ 从下方趋近一；弦上各点趋近 $n_\theta$，所以由连续性，$Rp(\theta,s)/b(s)$（二倍弦平均）趋近 $2p(n_\theta)$。再用 $U_d(1)=d+1$ 即定出系数。

## 20.2 等间距的脊给出一组正交基

定义第 $d$ 层的脊多项式 $Q_{d,\alpha}(x)=U_d(x\cdot n_\alpha)$。它只看点在法向 $n_\alpha$ 上的投影，但随着法向转动可以张成整层。

**命题 20.2（脊内积与有限角度重建）。** 有 $Q_{d,\alpha}\in V_d$，且
$$
\langle Q_{d,\alpha},Q_{d,\beta}\rangle
=\frac{\pi}{d+1}U_d(\cos(\alpha-\beta)).
\tag{20.3}
$$
令 $\alpha_j=\pi j/(d+1)$，$0\le j\le d$。这些角上的 $d+1$ 个脊构成 $V_d$ 的正交基，且对 $p\in V_d$，
$$
p(x)=\frac1{d+1}\sum_{j=0}^{d} p(n_{\alpha_j})\,Q_{d,\alpha_j}(x).
\tag{20.4}
$$

**证明。** 对任一 $q\in\mathcal P_{d-1}$，按上面的弦单项式计算，$Rq(\alpha,s)/b(s)$ 是次数低于 $d$ 的多项式；所以 $(Q_{d,\alpha}, q)$ 的内积经弦积分后按（20.1）归零。这给 $Q_{d,\alpha}\in V_d$。接着将 $Q_{d,\alpha}$ 沿法向 $\beta$ 作投影，再与 $U_d(s)$ 积分。用（20.2）和（20.1），得到 $\pi Q_{d,\alpha}(n_\beta)/(d+1)$，即（20.3）。所选两个不同角的差是 $\pi j/(d+1)$ 的非零整数倍且绝对值严格小于 $\pi$，在正弦商中分子为零、分母非零，因此正交。同角时平方范数是 $\pi$。这些非零脊的数量恰为维数，故为基。最后，在 $x=n_{\alpha_j}$ 处代入脊展开，只有对应的第 $j$ 项为 $d+1$ 倍自己的系数，直接解出（20.4）。

解析圆盘投影与脊和式的原始研究，可参阅 [Logan 与 Shepp 的论文](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Optimal-reconstruction-of-a-function-from-its-projections.pdf)。这里重建的是**固定次数层**；给有限角的一般数据，不可据此断言任意输入都由这些角度确定。

## 20.3 圆周角频率把同一层进一步分开

令 $\mathcal K_d=\{-d,-d+2,\ldots,d\}$。有限等比和给
$$
U_d(\cos t)=\sum_{\ell\in\mathcal K_d}e^{i\ell t}.
$$
对 $\ell\in\mathcal K_d$ 置
$$
Z_{d,\ell}(x)=\frac1{d+1}\sum_{j=0}^d e^{i\ell\alpha_j}Q_{d,\alpha_j}(x).
\tag{20.5}
$$

**推论 20.3（角频率基）。** $Z_{d,\ell}\in V_d$，其边界值为 $e^{i\ell\theta}$，各 $\ell$ 的 $Z_{d,\ell}$ 正交且平方范数为 $\pi/(d+1)$。

**证明。** 用上面的有限指数和展开每个脊的边界值。取出频率 $\ell'$ 的系数后剩下的离散和为 $(d+1)^{-1}\sum_j e^{i(\ell-\ell')\alpha_j}$。若两频率相同则为一；否则 $\ell-\ell'$ 是一个绝对值不超过 $2d$ 的非零偶整数，等比和为零。故边界值恰是指定频率。计算内积时用（20.3）的正交脊，剩下相同的离散和；每个脊的平方范数为 $\pi$，于是对角平方范数为 $\pi/(d+1)$。这些结果也说明，在同一个 $V_d$ 中指定这种边界值可以唯一选出多项式。

## 习题

<div data-mb-exercise="ch20-ex01">

直接沿弦积分求 $R(x_1)$ 与 $R(x_1^2-x_2^2)$，再用（20.2）核对。请说明这两个多项式分别为何在 $V_1,V_2$。

</div>

<div data-mb-exercise="ch20-ex02">

用圆周边界值找出 $Z_{2,0},Z_{2,2},Z_{2,-2}$ 的笛卡尔公式，并独立积分核对三者的平方范数。

</div>

<div data-mb-exercise="ch20-ex03">

多项式 $p(x)=|x|^2-1$ 的圆周边界值恒为零。它的 Radon 变换也为零吗？按次数层分开计算，并说明（20.2）为什么不与非零答案矛盾。

</div>

<div data-mb-exercise="ch20-ex04">

取 $p\in V_3$。若它在 $\alpha_0,\ldots,\alpha_3$ 的圆周采样值依次为 $2,0,-1,3$，写出 $p$ 的脊表示，并计算 $\|p\|_{L^2(B)}^2$。

</div>

<div data-mb-exercise="ch20-ex05">

证明径向多项式 $6|x|^4-6|x|^2+1$ 是 $Z_{4,0}$，并求出它的完整投影公式。

</div>
