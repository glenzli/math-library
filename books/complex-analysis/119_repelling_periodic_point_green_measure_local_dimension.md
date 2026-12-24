# 第一百一十九章 排斥周期点处 Green 平衡测度的精确局部维数

上一章借助一般的 Lipschitz 轨道控制，得到整个 Julia 集上一致成立的球质量上界。对于一个排斥周期点，我们还可利用局部全纯线性化，将它附近的逆动力学精确化为固定比例的缩小；平衡测度在单值逆分支上的质量又按次数的倒数缩放。两种缩放共同决定该点的局部维数，并能通过实际的欧氏距离和圆盘质量进行验证。本章证明这一点态公式，比较它与平衡测度平均 Lyapunov 指数的关系，并明确它不能无条件推广到所有点的典型维数。

## 119.1 排斥周期点与逆分支线性化

设 $p$ 为次数 $d\ge2$ 的多项式，$a$ 为周期 $m$ 的排斥点。记 $q=p^{\circ m}$，$q(a)=a$，

$$
\lambda=q'(a),\qquad|\lambda|>1,\qquad D=d^m.
$$

由于 $a$ 的轨道有界，它属于填充集 $K$。若 $a$ 在 $K$ 内部，则某个含 $a$ 的圆盘完全包含于 $K$，其上 $q^{\circ n}$ 一致有界。由 Cauchy 导数估计，$(q^{\circ n})'(a)$ 应有统一有限上界，但它等于 $\lambda^n$，矛盾。所以 $a\in J$。

由反函数定理，$q$ 在 $a$ 附近有一个局部逆 $f$，$f(a)=a,f'(a)=1/\lambda$。第88章的 Koenigs 线性化定理应用于该吸引逆分支，给出一个邻域中的共形坐标 $\phi$，满足 $\phi(a)=0,\phi'(a)\ne0$ 以及 $\phi(f(z))=\lambda^{-1}\phi(z)$。缩小范围，取 $s_0>0$ 使

$$
V_s=\phi^{-1}(\{|\zeta|<s\}),\qquad 0<s\le s_0
$$

位于该逆分支定义域，且有 $f(V_s)=V_{s/|\lambda|}$（旋转不改变圆盘），$q$ 将较小域 $V_{s/|\lambda|}$ 一一映至 $V_s$。因为 $\phi$ 及其局部逆在固定邻域全纯，其导数在 $a$ 非零，故存在正常数 $c,C$，对所有充分小 $s$，

$$
B(a,cs)\subset V_s\subset B(a,Cs).
$$

可以直接用 Taylor 展开的线性主项上下界得到两个包含，不需要声称共形坐标在任意大邻域双 Lipschitz。

## 119.2 平衡测度的单枝缩放

由 $q=p^{\circ m}$ 与 $p$ 的 Green 测度相同（第116章），其平衡关系为 $q^*\mu=D\mu$，即对 Borel 测试函数，积分所有计重原像的函数值之和等于 $D$ 倍原积分。若 $q$ 在开集 $V$ 上单叶且无临界点，$B\subset q(V)$ 为 Borel 集，则

$$
\mu((q|_V)^{-1}(B))=D^{-1}\mu(B).
$$

因为将逆像片段的指标作为测试函数时，给每个 $B$ 中目标恰好一个不重计的原像，其余目标没有落在该片段的原像。平衡关系的 Borel 形式已在第117章使用。

在上述 Koenigs 局部域上，由此

$$
\mu(V_{s_0|\lambda|^{-n}})=D^{-n}\mu(V_{s_0}),\qquad n\ge0.
$$

第118章证明 $\operatorname{supp}\mu=J$，且 $a\in J$，所以 $\mu(V_{s_0})>0$。令

$$
\kappa=\frac{\log D}{\log|\lambda|}
=\frac{m\log d}{\log|(p^{\circ m})'(a)|}.
$$

给定足够小的 $s>0$，选择 $n$ 使 $s_0|\lambda|^{-(n+1)}<s\le s_0|\lambda|^{-n}$，则由集合嵌套，对应质量夹在 $D^{-n-1}\mu(V_{s_0})$ 与 $D^{-n}\mu(V_{s_0})$ 之间。因为 $D^{-n}=(|\lambda|^{-n})^\kappa$，得 $\mu(V_s)\asymp s^\kappa$。再由欧氏圆盘和 $V_s$ 的包含式，得到

$$
\boxed{\mu(B(a,r))\asymp r^\kappa\quad(r\downarrow0),\qquad
\lim_{r\downarrow0}\frac{\log\mu(B(a,r))}{\log r}=\kappa.}
$$

这里的两侧常数可以依赖于具体周期点及选取的小坐标域。一般不能从双边界推出 $\mu(B(a,r))/r^\kappa$ 具有单个极限；Koenigs 圆盘的精确缩放已暗示可能存在离散尺度依赖。

## 119.3 Green 函数在周期点的最优点态增长指数

在同一逆坐标上，Green 关系也简化为 $G(f(z))=D^{-1}G(z)$。因 $G$ 连续且在固定小坐标域闭包有界，若 $z\in V_{s_0|\lambda|^{-n}}$，则 $z=f^{\circ n}(w)$ 对某个 $w\in V_{s_0}$ 成立，故 $G(z)\le D^{-n}\sup_{V_{s_0}}G$。在尺度之间插值并用欧氏包含，可得

$$
G(z)\le C'|z-a|^\kappa
$$

当 $z$ 足够靠近 $a$。这个式子控制相对于固定端点的增长，而不是说整个邻域内任意两点满足指数 $\kappa$ 的 Hölder 界（$\kappa$ 甚至可能大于一）。

指数 $\kappa$ 在点态增长意义下不能提高。确切地说，因 $a$ 在 $K$ 的边界，选取某个 $w\in V_{s_0}\setminus K$，故 $G(w)>0$ 且 $\phi(w)\ne0$。逆轨道 $z_n=f^{\circ n}(w)$ 满足 $|\phi(z_n)|=|\lambda|^{-n}|\phi(w)|$，因此 $|z_n-a|\asymp|\lambda|^{-n}$，同时 $G(z_n)=D^{-n}G(w)>0$。若存在任何 $\eta>0$ 使 $G(z)=O(|z-a|^{\kappa+\eta})$ 在 $a$ 附近成立，则沿该轨道 $D^{-n}G(w)\le C''|\lambda|^{-n(\kappa+\eta)}$，除掉 $D^{-n}=|\lambda|^{-n\kappa}$ 后右端趋零，矛盾。因此 $\kappa$ 是允许的最大点态幂次上界指数。

## 119.4 示例与平均指数的区别

对于 $p(z)=z^d$，所有 Julia 点位于单位圆，排斥周期 $m$ 的乘子模为 $d^m$，故局部维数为一，与均匀角测度一致。

对于 $p(z)=z^2-2$，排斥不动点 $2$ 的乘子为四，公式给 $\kappa=\log2/\log4=1/2$。其 Green 测度是区间 $[-2,2]$ 的反正弦概率测度 $d\mu=dx/(\pi\sqrt{4-x^2})$（前面 Chebyshev 章节给出）。直接积分可核对

$$
\mu(B(2,r))=\frac1\pi\int_{2-r}^2\frac{dx}{\sqrt{4-x^2}}
\sim\frac{\sqrt r}{\pi}.
$$

如此在区间端点的局部维数为 $1/2$，而内点因密度有限正值局部维数为一。即使平衡测度的平均 Lyapunov 指数为 $\log2$，特殊点处的局部维数也可以不同。

本章公式的分母是指定周期轨道的每步 Lyapunov 指数 $\frac1m\log|(p^{\circ m})'(a)|$，而不是 $\mu$ 平均的 $\chi_\mu(p)$。关于 $\mu$-几乎处处的局部维数和整体精确维数还需要额外的非均匀膨胀控制；仅从周期点公式、熵 $\log d$ 和平均 Lyapunov 指数正值，不能直接宣称所有点的局部维数均为 $\log d/\chi_\mu$。

## 119.5 习题

<div data-mb-exercise="ch119-ex01">

证明任何排斥周期点都处于 Julia 集而非填充 Julia 集内部。说明 Cauchy 导数估计为何与乘子模大于一矛盾。

</div>

<div data-mb-exercise="ch119-ex02">

证明在无临界点的单叶逆分支上，平衡测度按 $D^{-1}$ 缩放。并用 Koenigs 线性化归纳出局部域的精确质量缩放。

</div>

<div data-mb-exercise="ch119-ex03">

由 $V_s$ 的质量双边界及欧氏圆盘包含，严格证明局部维数极限。指出为什么这不保证归一化质量的极限存在。

</div>

<div data-mb-exercise="ch119-ex04">

对 $p(z)=z^2-c$（实数 $c>2$），求其正实不动点及乘子，并计算平衡测度在此点的局部维数，证明它严格小于 $1/2$。

</div>

<div data-mb-exercise="ch119-ex05">

证明在排斥周期点 $a$ 处 Green 函数的点态增长指数 $\kappa$ 是最优的。解释为什么此点态结论不等价于邻域的 Hölder 连续指数为 $\kappa$。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十九章)
