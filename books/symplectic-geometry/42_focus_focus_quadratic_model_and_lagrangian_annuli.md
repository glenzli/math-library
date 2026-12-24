# 第四十二章　两条可交换的二次 Hamilton 流，一条伸缩、另一条旋转，怎样产生奇异 Lagrange 纤维

作用角坐标建立在正则的紧 Lagrange 环面纤维之上，局部周期格可以取成常数的整数格。但是当联合 Hamilton 函数的秩降到零时，这些正则坐标及周期数据可能发生新的行为。一个最重要的四维例子是焦点–焦点（focus–focus）二次模型：它的一条流作伸缩，另一条流同时旋转两个复坐标，两条流严格交换。我们将显式求出全部联合水平集、其辛形式及局部作用一形式，再计算一条正则纤维从一侧横截面穿到另一侧需要的时间与角度，找出趋近奇异值时对数和辐角究竟从哪里出现。

## 42.1 直接构造两条可交换的 Hamilton 流

取 $(q_1,q_2,p_1,p_2)\in\mathbb R^4$，标准辛形式 $\omega=dq_1\wedge dp_1+dq_2\wedge dp_2$，沿用[第二章](02_hamiltonian_flows_symplectic.md)的约定 $\iota_{X_H}\omega=dH$。令

$$
a=q_1p_1+q_2p_2,\qquad b=q_1p_2-q_2p_1.
\tag{42.1}
$$

并令 $z=q_1+iq_2$、$w=p_1+ip_2$，则 $a+ib=\bar z w$。由 Hamilton 方程 $\dot q=H_p,\dot p=-H_q$，$a$ 的流为

$$
\Phi_a^t(z,w)=(e^t z,e^{-t}w),
$$

而 $b$ 的流为

$$
\Phi_b^\theta(z,w)=(e^{i\theta}z,e^{i\theta}w).
\tag{42.2}
$$

确实 $a$ 的梯度给 $\dot q=q,\dot p=-p$，$b$ 的梯度给 $\dot q=(-q_2,q_1)$、$\dot p=(-p_2,p_1)$。两份流都保 $\bar z w$ 不变，且乘因子的次序可以互换，故它们彼此交换。于是 Poisson 括号 $\{a,b\}=0$，两者构成二自由度的完全可积系统的显式局部模型。

令 $F(z,w)=\bar z w$，视为实二维映射。实微分为

$$
dF(\delta z,\delta w)=\overline{\delta z}w+\bar z\,\delta w .
$$

若 $z\ne0$，仅变化 $\delta w$ 就可使输出任取复数；若 $w\ne0$，仅变化 $\delta z$ 也如此。所以 $F$ 在原点以外皆实秩二，在原点微分为零。这是唯一临界点，临界值为零。要注意零值纤维中除了原点，还有大量正则点；“奇异纤维”表示它包含临界点，而非全部点都临界。

## 42.2 纤维的奇异集合与 Lagrange 性

对固定 $c=a+ib\ne0$，

$$
F^{-1}(c)=\{(z,c/\bar z):z\in\mathbb C^\times\},
$$

故它是与穿孔复平面微分同胚的圆柱。零值集合为

$$
F^{-1}(0)=(\mathbb C\times\{0\})\cup(\{0\}\times\mathbb C),
$$

是两张实二维平面在原点相交。不必借助局部模型分类定理，就可以看见这两份正则叶如何在奇点接到一起。这里仅计算给定的二次模型；一般满足某种非退化条件的完全可积系统是否能化成此模型是另外的辛正规形定理，本章不证明。

正则纤维的切空间处处由 $X_a,X_b$ 张成。确实两向量均切于联合水平集；若 $\lambda X_a+\mu X_b=0$，则由辛形式非退化性得 $\lambda da+\mu db=0$，而 $F$ 正则使二者独立，故 $\lambda=\mu=0$。两向量互相的辛配对为 $\omega(X_a,X_b)=da(X_b)=0$，它们所张成的二维空间为各向同性且维数为辛空间的一半，故为 Lagrange。零值纤维的两份平面自身也 Lagrange，因为分别取 $p=0$ 或 $q=0$ 时 $\omega$ 限制为零，但其交点不再是光滑 Lagrange 子流形。

现取固定 $\varepsilon>0$，截取双圆盘

$$
\mathcal U_\varepsilon=\{|z|\le\varepsilon,\ |w|\le\varepsilon\}.
$$

当 $0<|c|<\varepsilon^2$，联合水平集在其中成为紧环带

$$
|c|/\varepsilon\le |z|\le\varepsilon,\qquad
w=c/\bar z.
\tag{42.3}
$$

两侧边界是两个圆，分别由 $|w|=\varepsilon$ 与 $|z|=\varepsilon$ 给出。它不是紧无边界环面；仅凭这一局部模型不能直接套用作用角定理。下一章将说明如何具体拼接两侧边界得到真正的紧纤维。

## 42.3 对数半径与角度给出正则辛坐标

在 $z\ne0$ 区域取 $z=re^{i\theta}$，$r>0$，局部选定 $\theta$ 的实值提升，并设 $x=\log r$。用 $c=a+ib=\bar z w$ 消去 $w$，即 $w=(a+ib)e^{i\theta}/r$。令标准余切一形式 $\lambda=p_1\,dq_1+p_2\,dq_2$（按此约定 $\omega=-d\lambda$）。因为

$$
\bar w\,dz=\frac{(a-ib)e^{-i\theta}}r e^{i\theta}(dr+ir\,d\theta),
$$

取实部得到 $\lambda=a\,dr/r+b\,d\theta$，于是

$$
\boxed{\lambda=a\,dx+b\,d\theta,\qquad
\omega=dx\wedge da+d\theta\wedge db.}
\tag{42.4}
$$

这证明 $(x,\theta,a,b)$ 是直接可计算的正则辛坐标，$\theta$ 整体上取值于 $\mathbb R/(2\pi\mathbb Z)$。在固定 $(a,b)$ 纤维上，$\lambda$ 是闭一形式 $\lambda_c=a\,dx+b\,d\theta$。绕 $\theta$ 正向一周的作用积分恰为 $2\pi b$；这是其沿圆方向的唯一独立周期。另一方面 $\lambda_c$ 在径向 $x$ 方向的读数为常数 $a$，它在每条固定 $\theta$ 的径向段上可积分，取决于这两个端点的对数半径差。

式 (42.4) 中 $X_a=\partial_x$、$X_b=\partial_\theta$，与上节的伸缩和旋转一致。特别地，$b$ 流时间 $2\pi$ 返回所有正则点；$a$ 流单独没有正周期，因为改变了正半径 $r$。所以在未拼接的正则纤维上，只有一维周期格；闭角流不足以给出完整阶数二的环面周期格。

## 42.4 穿过环带的对数时间与相对辐角

记环带的内侧为 $B_c=\{|w|=\varepsilon\}$，外侧为 $A_c=\{|z|=\varepsilon\}$。假设 $c\ne0$，从内侧开始，$a$ 流让 $z$ 的半径按 $e^t$ 放大，直到它等于 $\varepsilon$。所需时间恰为

$$
\boxed{\ell(c)=\log\frac{\varepsilon^2}{|c|}>0.}
\tag{42.5}
$$

与此同时 $z,w$ 的各自角度保持不变。由于 $w=c e^{i\theta}/r$，内侧自然用 $\phi=\arg w$ 标记，外侧自然用 $\theta=\arg z$ 标记，这两个角度在同一纤维上满足

$$
\phi=\theta+\arg c\pmod{2\pi}.
\tag{42.6}
$$

因此若从内侧的 $\phi=\phi_0$ 出发，只沿 $a$ 流穿过环带，到达外侧的角为 $\phi_0-\arg c$。若要求在外侧回到相同数值的角标，就还须额外沿 $b$ 流旋转 $\arg c$（模 $2\pi$）。对应的两份流时间组合为 $(\ell(c),\arg c)$。这一组合目前不是原局部纤维上的周期，因为出发点和终点位于不同边界；但是它正是下一章拼接成环面后增加的那条闭路时间。

当 $c\to0$，伸缩时间 $\ell(c)$ 发散。沿固定 $\theta$ 的径向段，纤维作用积分为 $a\ell(c)$；再沿角方向转动一份实值提升的角度 $\alpha=\arg c$，作用贡献 $b\alpha$，因此整个局部通过路径的 $\lambda_c$ 积分为

$$
a\ell(c)+b\alpha .
\tag{42.7}
$$

若沿绕原点一圈的底空间闭路连续选择角提升，则 $\alpha$ 在返回时增加 $2\pi$，相应角路径多转一周。这提供了周期格剪切的直观来源；但要使它成为真正可积系统的全局 monodromy，还须明确拼接和辛形式的相容性，而不是只观察多值的复对数。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 直接计算 $X_a,X_b$ 的四个实坐标分量，证明它们的 Lie 括号为零，并说明为何 $a,b$ 沿任意一份流都守恒。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 取 $c=1+2i$，初态 $z=e^{i\pi/4}$，求 $w$，再沿 $a$ 流时间 $\log2$、沿 $b$ 流角 $\pi/2$。核对最终 $\bar z w$ 仍为 $c$。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 令 $c=0$ 而 $z\ne0,w=0$，写出 $dF$ 的秩与联合纤维切空间。这一处是否是奇异点？与原点的秩相比如何？

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 取 $\varepsilon=2$、$c=i$。计算内外半径、从内至外伸缩时间、两侧自然角度差以及 (42.7) 的通过路径作用积分（选择 $\arg i=\pi/2$）。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 对一列趋零的 $c\ne0$，在每条截取环带中选 $|z|=\sqrt{|c|}$ 的横向闭圆。证明整闭圆在环境空间中一致趋向原点；求其 $\lambda_c$ 积分并验证趋于零。

</div>
