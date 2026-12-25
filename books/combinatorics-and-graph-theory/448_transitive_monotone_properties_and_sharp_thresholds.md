# 第四百四十八章　传递单调性质与锐阈值：为何坐标对称的随机组合结构常在窄概率窗口内改变行为？

随输入包含概率增加，一个单调性质从不成立变为成立，其中间区域的宽度是随机组合数学的重要研究对象。仅知道性质单调，或者仅知道它的总影响力控制方差，都不足以保证随着坐标数变大，这个区域会缩窄。额外的结构常来自坐标的传递对称性：没有一个预先特殊的输入坐标在规则中占据独特地位。借助上一章的 Russo 导数公式及对偏置乘积空间的超收缩估计，我们将证明一个 Friedgut–Kalai 型的内部参数锐阈值结论。我们的证明明确限制偏置远离零和一，因此不会把它错误应用于趋近端点的随机图阈值。

## 448.1 偏置立方体上的噪声与统一常数

沿用第 447 章的 $\{0,1\}^m$ 立方体及 Bernoulli 乘积概率 $\mathbb P_p$，$0<p<1$。对每个坐标，以概率 $\rho$ 保留当前取值，以概率 $1-\rho$ 重新按 Bernoulli$(p)$ 分布选择一个独立值，定义乘积噪声算子 $T_{\rho,p}$（$0\le\rho\le1$）。第 447.1 节定义的中心化字符在重采时有零期望，故

$$
 T_{\rho,p}\chi_S^{(p)}=\rho^{|S|}\chi_S^{(p)}.
 \tag{448.1}
$$

这个算子是各坐标以速率一重采的连续时间链在时刻 $t=-\log\rho$ 的转移半群（$\rho>0$）。在单坐标空间，生成元为 $Q_p=\Pi_p-I$，其中 $\Pi_p$ 是对 Bernoulli$(p)$ 取均值的算子；平稳最小概率 $\min(p,1-p)$，谱隙为一。

固定参数 $a\in(0,1/2]$，仅考虑 $a\le p\le1-a$。由式 (443.6)，单坐标可以使用统一的对数 Sobolev 常数

$$
 \alpha_a=\frac1{2(1+\log(1/\sqrt a))}>0.
$$

再由式 (444.6)，整个独立速率一的乘积链同样可以取常数 $\alpha_a$，无须为 $2^m$ 个状态的整体最小概率另行估计。应用超收缩定理式 (445.5)，

$$
 1<r\le q,\qquad \rho\le
 \left(\frac{r-1}{q-1}\right)^{1/(2\alpha_a)}
 \quad\Longrightarrow\quad
 \|T_{\rho,p}g\|_{q,p}\le\|g\|_{r,p}.
 \tag{448.2}
$$

这里 $g$ 是任意实函数，范数取 $\mathbb P_p$。对数 Sobolev 常数的取法使该不等式对给定区间中的所有偏置同时有效。

## 448.2 偏置 KKL 型估计

对布尔指标函数 $f$，记 $\delta=\max_i I_i^{(p)}(f)$，$I=I^{(p)}(f)$。与第 446 章一样，将超收缩作用于坐标中心差分 $D_if=f-\mathbb E_i f$。取 $r=4/3,q=2$，并令
$\rho_0=3^{-1/(2\alpha_a)}\in(0,1)$。由式 (448.2) 及傅里叶展开，

$$
 \sum_{S\ni i}\rho_0^{2|S|}\widehat f_p(S)^2
 =\|T_{\rho_0,p}D_i f\|_{2,p}^2
 \le\|D_i f\|_{4/3,p}^2
 \le (I_i^{(p)}(f))^{3/2}.
$$

最后一项使用 $D_if$ 在第 $i$ 位非关键时为零，在关键时绝对值至多一（第 447.2 节）。求和得

$$
 \sum_{S\ne\varnothing}|S|\rho_0^{2|S|}\widehat f_p(S)^2
 \le\sqrt\delta\,I.
 \tag{448.3}
$$

设 $L=\log(1/\delta)>0$（暂取 $0<\delta<1$），$b=-\log(\rho_0^2)=\log3/\alpha_a>0$。对于任意非负整数 $k$，用式 (448.3) 控制低于等于 $k$ 的非恒定 Fourier 层，得到

$$
 \sum_{1\le|S|\le k}\widehat f_p(S)^2
 \le e^{bk}\sqrt{\delta}\, I.
$$

高层部分由式 (447.5) 得

$$
 \sum_{|S|\ge k+1}\widehat f_p(S)^2
 \le\frac{p(1-p)I}{k+1}\le\frac{I}{k+1}.
$$

选 $k=\lfloor L/(4b)\rfloor$，则低层系数至多 $e^{-L/4}$，且 $1/(k+1)<4b/L$。因此

$$
 \operatorname{Var}_p(f)
 \le I\left(e^{-L/4}+\frac{4b}{L}\right)
 \le \frac{C_a I}{L},\qquad C_a=4/e+\frac{4\log3}{\alpha_a}.
$$

这里使用 $Le^{-L/4}\le4/e$。整理得到偏置影响力界

$$
 \boxed{\ I^{(p)}(f)\ge
 \frac{\operatorname{Var}_p(f)}{C_a}\log(1/\delta),
 \quad a\le p\le1-a,\quad 0<\delta\le1.\ }
 \tag{448.4}
$$

$\delta=1$ 时右端为零，结论显然；$\delta=0$ 时由式 (447.5) 可知方差零，函数为常数，所以不需要把 $\log(1/\delta)$ 赋值为无穷大。常数 $C_a$ 仅依赖偏置区间边界 $a$，不依赖维数。

进一步，对于 $m\ge2$ 的非恒定指标函数，有

$$
 \delta\ge \frac{\operatorname{Var}_p(f)\log m}{2C_a m}.
 \tag{448.5}
$$

如果 $\delta<m^{-1/2}$，由 $m\delta\ge I$ 和式 (448.4)，再用 $\log(1/\delta)>\frac12\log m$ 得结论。若 $\delta\ge m^{-1/2}$，利用 $\log m\le\sqrt m$，方差不超过 $1/4$，并注意 $2C_a>1$，即可得到同样的下界。常数函数两侧均零。这个证明保留了偏置 Fourier 基的完整尺度，并不假设 $\mathbb P_p$ 是均匀分布。

## 448.3 传递对称性使总影响力大于平均下界

设一个坐标置换群 $\mathcal G$ 作用于 $[m]$，若任意两坐标 $i,j$ 都有某个 $\sigma\in\mathcal G$ 使 $\sigma(i)=j$，称其作用传递。假定对任意 $\sigma\in\mathcal G$ 与输入 $x$，$f(\sigma x)=f(x)$，其中 $\sigma x$ 按 $\sigma$ 重新排列坐标。由于偏置乘积概率在任何坐标置换下不变，某坐标的关键事件在置换下恰交换到对应坐标，于是 $I_i^{(p)}(f)=I_{\sigma(i)}^{(p)}(f)$。传递性迫使全部坐标影响力相等：

$$
 I^{(p)}(f)=m\delta.
$$

将式 (448.5) 乘以 $m$ 得

$$
 I^{(p)}(f)\ge
 \frac{\log m}{2C_a}\operatorname{Var}_p(f).
 \tag{448.6}
$$

如果缺少对称性，式 (448.5) 仅说明至少有一个影响力较大，不能自动乘以全部坐标数。这正是对称性在锐阈值推导中的具体作用。

在随机图的典型情形中，输入坐标是完全图的潜在无向边。任意顶点重命名诱导这些边的置换，并对所有无向边传递。任意不依赖顶点名字的图性质都在这种作用下不变。如果它还关于加边单调，则满足下一节的假设。注意若考察“一个指定顶点的度数达到某值”，它通常不具有全部潜在边上的传递对称性，故不能直接引用这一结论。

## 448.4 Friedgut–Kalai 型内部参数锐阈值

**定理。** 设 $f:\{0,1\}^m\to\{0,1\}$ 非恒定、单调增加、具有传递坐标对称性，$m\ge2$。令 $F(p)=\mathbb E_p f$，固定 $a\in(0,1/2)$。则在 $a\le p\le1-a$ 内满足

$$
 \boxed{\ F'(p)\ge
 \frac{\log m}{2C_a}F(p)(1-F(p)).\ }
 \tag{448.7}
$$

**证明。** 由 Russo 公式，$F'(p)=I^{(p)}(f)$；由传递对称性及式 (448.6)，$I^{(p)}(f)\ge(\log m)\operatorname{Var}_p(f)/(2C_a)$；而指标函数的方差为 $F(p)(1-F(p))$，合并即证。

令 $0<\varepsilon<1/2$。因 $f$ 非恒定单调，$F$ 连续严格增加且从 0 到 1，所以分别有唯一参数 $p_\varepsilon$ 和 $p_{1-\varepsilon}$ 满足 $F(p_\varepsilon)=\varepsilon,F(p_{1-\varepsilon})=1-\varepsilon$。若这两个参数均落在 $[a,1-a]$ 内，则对 $p$ 在它们之间，

$$
 \frac{d}{dp}\log\frac{F(p)}{1-F(p)}
 =\frac{F'(p)}{F(p)(1-F(p))}
 \ge\frac{\log m}{2C_a}.
$$

积分两端，

$$
 2\log\frac{1-\varepsilon}{\varepsilon}
 \ge\frac{\log m}{2C_a}(p_{1-\varepsilon}-p_\varepsilon).
$$

因此中间概率区域宽度满足

$$
 \boxed{\ p_{1-\varepsilon}-p_\varepsilon
 \le\frac{4C_a}{\log m}\log\frac{1-\varepsilon}{\varepsilon}.\ }
 \tag{448.8}
$$

这正是一个锐阈值结论：当维数增大且参数位于固定内部区间时，从概率 $\varepsilon$ 到 $1-\varepsilon$ 所需的偏置变化量至多为 $O_{a,\varepsilon}(1/\log m)$。并非所有单调事件都满足其前提，也不是说阈值必然恰为此数量级，实际可以更窄。

## 448.5 只已知中位点时的推论

在应用中有时只知道中位点 $p_{1/2}$ 远离 0、1，还不知道其他概率水平是否仍在同一内部区间。这也可以用式 (448.7) 处理。

假设对于一列随 $m\to\infty$ 变化的上述函数，存在固定 $a\in(0,1/2),\zeta\in(0,1/2-a)$，使中位点满足

$$
 a+\zeta\le p_{1/2}\le1-a-\zeta.
$$

从 $p_{1/2}$ 向右积分式 (448.7) 的对数优势形式至 $p=1-a$，得到

$$
 \log\frac{F(1-a)}{1-F(1-a)}
 \ge\zeta\frac{\log m}{2C_a}.
$$

故 $F(1-a)\to1$。同理从 $p=a$ 向中位点积分，得到 $\log(F(a)/(1-F(a)))\le-\zeta\log m/(2C_a)$，所以 $F(a)\to0$。因此对任意固定 $\varepsilon\in(0,1/2)$，当 $m$ 足够大时，两个参数 $p_\varepsilon,p_{1-\varepsilon}$ 都位于内部区间；式 (448.8) 便可直接使用。这个推论避免了先假定结论中的两侧概率水平已远离端点的问题。

## 448.6 两个对照例子

第一个例子是奇数维多数事件 $f(x)=\mathbf1_{\{\sum_i x_i>m/2\}}$。它单调、对所有坐标置换不变，而且于 $p=1/2$ 由互补变换恰有 $F=1/2$。因此满足上述中位点推论，得到固定概率水平间宽度 $O_\varepsilon(1/\log m)$。实际还可用和的浓缩给更窄尺度：取 $p=1/2+c/\sqrt m$（$m$ 充分大时在 $(0,1)$），则 $W$ 均值 $m/2+c\sqrt m$、方差至多 $m/4$，故

$$
 \mathbb P_p(W\le m/2)\le\frac{1}{4c^2}.
$$

选择足够大的固定 $c$ 使该上界不超过 $\varepsilon$，再对 $p=1/2-c/\sqrt m$ 使用互补性，得到多数事件宽度 $O_\varepsilon(m^{-1/2})$。它说明普遍锐阈值定理的上界不一定精确。

第二个例子是“至少一个一”，即 $F(p)=1-(1-p)^m$。它也单调且传递对称，但中位点 $p_{1/2}=1-2^{-1/m}\to0$。各固定概率水平 $p_u=1-(1-u)^{1/m}$ 都趋近零，因而不满足本章内部参数前提。事实上其宽度为

$$
 p_{1-\varepsilon}-p_\varepsilon
 =(1-\varepsilon)^{1/m}-\varepsilon^{1/m}
 =\frac{\log((1-\varepsilon)/\varepsilon)}m+O_\varepsilon(m^{-2}).
$$

尽管这个例子也具有很窄的阈值，原因由具体概率公式直接可见，却不能据此将本章内部估计无条件推广到趋近零或一的所有事件。在那些区域，对偏置的依赖可能成为实质，必须使用更细的偏置影响力不等式。

## 习题

<div data-mb-exercise="ch448-ex01">

对 $a=1/4$，计算本章可用的统一对数 Sobolev 常数 $\alpha_a$ 及 $C_a$（可保留自然对数），给出 $\varepsilon=1/10$ 时式 (448.8) 的显式内部阈值宽度上界。

</div>

<div data-mb-exercise="ch448-ex02">

在一个 $n$ 点的 Erdős–Rényi 随机图模型中，将所有 $\binom n2$ 个潜在无向边作为输入坐标。证明“存在一个三角形”是单调且坐标传递不变的性质；解释为什么只有当考察的两个概率水平落在固定内部区间时，本章定理才直接给出宽度上界。

</div>

<div data-mb-exercise="ch448-ex03">

函数 $f(x)=x_1$ 定义在 $m\ge2$ 维偏置立方体上。求其阈值宽度 $p_{1-\varepsilon}-p_\varepsilon$，说明其不趋于零与式 (448.8) 并不矛盾。

</div>

<div data-mb-exercise="ch448-ex04">

给奇数维多数函数，证明其中位点为 $1/2$。取固定 $\varepsilon=1/16$，用 Chebyshev 不等式给考察维数充分大时 $p_{1-\varepsilon}-p_\varepsilon$ 的 $O(m^{-1/2})$ 显式上界。

</div>

<div data-mb-exercise="ch448-ex05">

给“全部坐标为 1”的事件，计算 $F(p)$、其中位点及 $p_{1-\varepsilon}-p_\varepsilon$ 的准确表达。解释当 $m\to\infty$ 时阈值趋向哪个端点，以及为何内部参数锐阈值定理不能直接使用。

</div>
