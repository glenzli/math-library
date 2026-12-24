# 第三十七章　接触 Hamilton 流改变体积时，还能不能找到真正守恒的测度

接触 Hamilton 流与普通辛 Hamilton 流的一个表面差异，是接触体积可能随时间膨胀或收缩，函数自身也未必守恒。但是这两种变化并不独立：它们使用同一个沿 Reeb 方向的导数。只要 Hamilton 函数不为零，就可以用这一函数重新给接触形式标定尺度，使原来的速度场成为 Reeb 场，并得到严格不变的加权体积。零集附近权重又会发生奇异化，这是不能直接把局部守恒推进成全局守恒概率的原因。

## 37.1 非零 Hamilton 函数给出新的 Reeb 形式

设 $(M^{2n+1},\alpha)$ 为共定向接触流形，$H:M\to\mathbb R$ 为光滑自治函数。沿用[第四章](04_contact_hamiltonians_and_symplectization.md)的符号

$$
\alpha(X_H)=H,\qquad
\iota_{X_H}d\alpha=R_\alpha(H)\alpha-dH,\qquad
X_H(H)=H R_\alpha(H).
$$

因此沿局部流 $\phi_t$，

$$
H(\phi_t(x))=H(x)\exp\left(\int_0^tR_\alpha(H)(\phi_s(x))\,ds\right).
\tag{37.1}
$$

在任何流存在的有限时间内，$H$ 的符号保持不变，特别是零集也是不变集。这一结论不要求 $0$ 是正则值。

在开集 $M\setminus H^{-1}(0)$ 上定义 $h=|H|$、$\epsilon=\operatorname{sgn} H$ 和正余定向的新形式 $\beta=\alpha/h$。$\epsilon$ 在每个连通分支内恒定，$\beta$ 接触，因为

$$
\beta\wedge(d\beta)^n=h^{-(n+1)}\alpha\wedge(d\alpha)^n.
$$

这里 $d\beta=h^{-1}d\alpha-h^{-2}dh\wedge\alpha$，含另一个 $\alpha$ 的楔积项都消失。利用 $X_H(h)=h R_\alpha(H)$，缩并可得

$$
\begin{aligned}
\iota_{X_H}d\beta
&=h^{-1}(R_\alpha(H)\alpha-dH)\\
&\qquad-h^{-2}\big(X_H(h)\alpha-H\,dh\big)=0,
\end{aligned}
$$

其中 $dH=\epsilon dh$。而 $\beta(X_H)=\epsilon$，所以

$$
\boxed{X_H=\epsilon\,R_\beta.}
\tag{37.2}
$$

在正 Hamilton 分支，原来的向量场就是 $\alpha/H$ 的 Reeb 场，而不只是它的某种状态依赖时间变换。在负分支，它是 $\alpha/|H|$ 的 Reeb 场取反。两边的统一写法保留正余定向，避免 $H<0$ 时直接除以 $H$ 所造成的余定向翻转。

## 37.2 体积变与不变是一份补偿关系

取 $\mu=\alpha\wedge(d\alpha)^n$ 作为正体积形式。由第四章的散度恒等式 $\mathcal L_{X_H}\mu=(n+1)R_\alpha(H)\mu$，结合 $X_H(h)=h R_\alpha(H)$，得到

$$
\boxed{\mathcal L_{X_H}\big(h^{-(n+1)}\mu\big)=0.}
\tag{37.3}
$$

这个体积正好是 $\beta\wedge(d\beta)^n$，也可由 (37.2) 及 Reeb 场严格保持 $\beta$ 得到。更精确地，普通体积拉回为

$$
\phi_t^*\mu
=\left(\frac{H\circ\phi_t}{H}\right)^{n+1}\mu
\quad\text{在 }H\ne0\text{ 时}.
\tag{37.4}
$$

因为 (37.1) 给出的比值和第四章接触形式拉回的正因子相同，所以普通体积的变化完全被权重的逆比例抵消。若 $H\circ\phi_T(x)=H(x)\ne0$，则在该点普通体积乘子为一；即使中间有所缩放也不会留下终态体积乘子的偏差。

此外，在 $H(x)\ne0$ 的周期点 $x$ 上（$\phi_T(x)=x$），有 $\int_0^T R_\alpha(H)(\phi_s(x))\,ds=0$。此时 $\phi_T^*\alpha=\alpha$ 在该点成立，并且对 $\xi_x=\ker\alpha_x$ 有

$$
d\alpha_x(D\phi_T v,D\phi_T w)=d\alpha_x(v,w),
\qquad v,w\in\xi_x.
$$

理由是 $\phi_T^*d\alpha=d(f\alpha)=df\wedge\alpha+f\,d\alpha$，在 $\xi_x$ 上第一项消失，周期点的 $f(x)=1$。所以非零 Hamilton 周期轨道的接触平面线性返回严格保辛，并非只能保共形辛结构；在零集的周期轨道上则不能使用 $H$ 比值来作同样推断。

## 37.3 紧流形上的有限测度与回归

设 $M$ 闭且 $H$ 处处不为零。紧性给 $h$ 的正下界，$X_H$ 在闭流形上完备，故 (37.3) 给出全局有限、处处正的平滑不变体积。除以其总质量便得到不变概率测度。用 Poincaré 回归论证可知几乎每个点沿时间一映射反复接近自身。

为说明这里所需的测度假设，设 $T=\phi_1$ 为时间一映射，$\nu=h^{-(n+1)}\mu$。在任一可测集合 $U$ 内，将进入后永不再次返回 $U$ 的点记为 $W$。$T^j W$（$j\ge0$）两两不交，否则某个 $W$ 中的点会在正时间返回 $U$。不变性使这些集的测度相同，而全空间测度有限，故 $\nu(W)=0$。集 $U$ 中只返回有限次的点，在最后一次返回后落进 $W$，因此包含在可数个 $T^{-j}W$ 的并中，也为零。取可数拓扑基并去掉所有这样的零测集，就得到几乎处处回归。

例如 $n\ge1$ 时，不可能有一个周期轨道吸引某个非空开集的全部初始点。如果有，从该开集选一个不在轨道上的小开球，其点与周期轨道保持一个正距离；球测度为正，但这些点若最终接近周期轨道就无法无限返回该球，违反回归。这里的限制来自全局有限的不变测度，不是说所有轨道都周期，也不排除零测度集合上的特殊渐近行为。

## 37.4 零集附近为何不能简单归一化

若 $0$ 为 $H$ 的正则值且零集非空，选择任一点附近的局部坐标 $(u,y)$，令 $u=H$，其他坐标 $y$ 在小盒内。普通接触体积的正系数是光滑不消失函数，可在小闭盒内统一下界为正。因此在任一侧的局部积分下界与

$$
\int_0^\delta u^{-(n+1)}\,du
$$

成正比；对 $n\ge0$ 都发散。所以不能把 (37.3) 的非零分支密度跨过一个正则零集归一成全流形上的有限概率测度。即使原流形紧，权重在边界附近的奇异性也无法自动消掉。

**例 37.1。** 在三维 Darboux 坐标 $\alpha=dz-y\,dx$ 中取 $H=z$。第四章已算出 $X_H=y\partial_y+z\partial_z$，流在 $z>0$ 和 $z<0$ 分支将 $(x,y,z)$ 送到 $(x,e^t y,e^t z)$。普通体积 $\alpha\wedge d\alpha=dz\wedge dx\wedge dy$ 的乘子为 $e^{2t}$，而加权体积 $|z|^{-2}\,dz\wedge dx\wedge dy$ 严格不变。任何靠近 $z=0$ 的有体积小盒的密度积分发散；非零轨道在负时间可接近零集，也并不矛盾。下一章将不再依赖这个发散权重，直接在零集中找到 Hamilton 流所描出的特征方向。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 验证将一个处处为负的常数 $H=-a$（$a>0$）代入后，接触 Hamilton 场为何是新形式 $\alpha/a$ 的负 Reeb 场。求其普通体积乘子与加权体积。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 在 $\alpha=dz-y\,dx$ 下取 $H=e^z$，求 $X_H$ 与 $H$ 沿轨道的变化律，给出 $H$ 非零区域的不变体积密度，并验证流的某些分支为什么不一定完备。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 设 $\phi_T$ 对某一非零 Hamilton 初值的终值满足 $H(\phi_T(x))=3H(x)$。求接触形式及普通接触体积在该点的拉回因子，检查加权体积的补偿。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 在三维 $H=z$ 的例子中取盒子 $0\le x,y\le1,\ \varepsilon\le z\le1$。求加权体积的质量并比较其在 $\varepsilon\to0$ 时的普通体积。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 在闭接触流形上，假设 $H$ 处处不为零，解释周期轨道附近不存在一个被它完全吸引的正体积开盆的结论需要哪些假设。若 $H$ 有正则零集，为什么这个证明不能照搬到邻接该零层的整个非零分支？

</div>

[查看本章题解](SOLUTIONS.md#第三十七章)
