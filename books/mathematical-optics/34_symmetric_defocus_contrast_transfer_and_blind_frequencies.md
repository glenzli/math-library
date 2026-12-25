# 第三十四章　两张离焦照片能放大相位，却也可能刚好漏掉一圈细节

按上一章的办法，需要知道亮度沿传播距离的导数，但相机实际拍的是相隔有限距离的两个平面。把它们拉远一些，微弱变化可能更好测，但某些空间尺度的相位在两个平面上反而会留下完全相同的一阶明暗，是差分真正的盲点。把相机挪近也不是一劳永逸：同样的读出噪声除以很小的间距会变大。本章从 Fresnel 传播的精确频率乘子出发，找出这一对冲突来自哪里，再用多组离焦测量比较「没有精确盲点」与「反演确实稳定」这两句话。

## 34.1　对称离焦先分开振幅和相位

考虑均匀参考平面，出射面振幅为 $u(x,0)=1+\varepsilon[a(x)+i\varphi(x)]$，$a,\varphi$ 为实，且在 $\mathbb R^d$ 上取 Schwartz 类以便直接使用 Fourier 变换。$\varepsilon$ 很小时，$a$ 是一阶振幅变化，$\varepsilon\varphi$ 是一阶相位。取空间变换 $\widehat f(\xi)=\int e^{-ix\cdot\xi}f(x)\,dx$。第六章的近轴传播乘子为 $e^{-i\chi}$，$\chi=z|\xi|^2/(2\kappa)$。若 $I^{(1)}(z)=\partial_\varepsilon I(z)|_{\varepsilon=0}$，则
$$
 \widehat{I^{(1)}}(z,\xi)
       =2\cos\chi\,\widehat a(\xi)+2\sin\chi\,\widehat\varphi(\xi).
 \tag{34.1}
$$
推导只需用 $I^{(1)}=2\operatorname{Re}P_z(a+i\varphi)$，其中 $P_z$ 是传播算子；$\cos\chi$ 与 $\sin\chi$ 为实偶乘子，分别给出实场乘积的实部。实际强度还有 $\varepsilon^2|P_z(a+i\varphi)|^2$；不能把一阶公式当作强物体的精确测量方程。

令 $h>0$，选参考面两侧（有相同传播坐标约定）的离焦距离 $\pm h$ 并定义归一差额
$$
 D_h=\frac{I^{(1)}(h)-I^{(1)}(-h)}4,\qquad
 \widehat D_h(\xi)=\sin\theta\,\widehat\varphi(\xi),\qquad
 \theta=\frac{h|\xi|^2}{2\kappa}.
 \tag{34.2}
$$
偶的振幅项消失，奇的相位项保留；加和则相反。这里把对称离焦差额除以四是为了把观测归一到单一乘子。物理读数 $[I(h)-I(-h)]/(4\varepsilon)$ 还含有 $O(\varepsilon)$ 的差额。这个近似属于线性对比传递方法，原始推导背景可见 [Guigay 的 Fresnel 全息分析](https://jglobal.jst.go.jp/en/detail?JGLOBAL_ID=201002023471180397)，实际多距离反演可对照[同行给出的测量构造](https://journals.iucr.org/s/issues/2010/06/00/kt5025/index.html)。

## 34.2　用有限差分代替导数，会多出一个 sinc

在单位参考强度的一阶方程中，$-\Delta\varphi=\kappa\partial_z I^{(1)}(0)$。若以 $[I^{(1)}(h)-I^{(1)}(-h)]/(2h)$ 代替导数，再按上一章的 Poisson 解还原，得到
$$
 \widehat{\varphi_{\rm fd}}(\xi)
   =\frac{\sin\theta}{\theta}\widehat\varphi(\xi),\qquad \xi\ne0 .
 \tag{34.3}
$$
所以即使差分准确到 $O(h^2)$，该描述也是对固定空间频率小 $h$ 的误差。相同的 $h$，在高频上 $\theta$ 按 $|\xi|^2$ 增大，最后会衰减到零、甚至翻转符号。在 $\theta=m\pi$、$m$ 为正整数时，(34.2) 的相位对比灵敏度严格为零。在周期视场里，若某离散频率恰落在该位置，其相位模态真的消失；在连续 Fourier 空间，这些球面本身是零测集，但可以让相位谱集中到任意薄的邻域，因而同样没有统一稳定的反解。

原始差额的噪声量保持不变时，若简单除以 $\sin\theta$ 以校正 (34.3)，靠近盲点就会放大噪声。即便在第一带的小 $\theta$ 区间，有限读数差同样要除以大约 $h|\xi|^2/(2\kappa)$。缩小 $h$ 可以减少 $\sin\theta/\theta$ 与一的差，却让固定噪声的相对影响增加；两件事没有因换用同一公式而抵消。

## 34.3　多组选距能补零，但稳定性要逐频量

设 $J\ge1$ 个正距离 $h_j$ 各有两侧差分数据，记 $s_j(\xi)=\sin(h_j|\xi|^2/(2\kappa))$。在每个频率写 $\widehat D_j=s_j\widehat\varphi+E_j$，$E_j$ 为噪声；给定正权 $w_j$，比较
$$
 W(\xi)=\sum_j w_j s_j(\xi)^2,\qquad
 \widehat{\varphi}_{\rm LS}=
      \frac{\sum_jw_j s_j\widehat D_j}{W(\xi)}
      \quad(W(\xi)>0).
 \tag{34.4}
$$

**定理 34.1（按共同频带度量的多距反演）。** 如果观测带 $\Omega$ 上 $W\ge w_\ast>0$，则加权最小二乘满足
$$
 \big\|\widehat{\varphi}_{\rm LS}-\widehat\varphi\big\|_{L^2(\Omega)}
 \le w_\ast^{-1/2}
       \left(\sum_j w_j\|E_j\|_{L^2(\Omega)}^2\right)^{1/2}.
 \tag{34.5}
$$
两组正距离的比例为无理数时，在任何固定的紧环带 $0<r_{\min}\le|\xi|\le r_{\max}<\infty$，总有这样的 $w_\ast$。在整个连续频域上，即使没有非零共同盲点，仍不保证统一稳定。

**证明。** 按频率最小化 $\sum_jw_j|\widehat D_j-s_j p|^2$，正规方程给 (34.4)。误差分子是 $\sum w_js_jE_j$，Cauchy–Schwarz 后除以 $W$ 得逐频界 $(\sum_jw_j|E_j|^2)^{1/2}/\sqrt W$，积分即得 (34.5)。若两组距离在非零频率处同为零，则两相位为非零整数乘 $\pi$，其比等于两距离之比，不可能是无理数。因此在紧环带 $W$ 由连续性取得正最小值。

在无限频带，先忽略零频附近 $W\to0$ 的问题。令 $\alpha=h_2/h_1$ 无理，取半径使第一组相位正好 $m\pi$，则第二组相位为 $\alpha m\pi$。对任意正整数 $N$，把 $0,\alpha,\ldots,N\alpha$ 的小数部分放入 $N$ 个等长区间，可找到 $1\le m\le N$ 使其到某个整数的距离 $\|\alpha m\|_{\mathbb R/\mathbb Z}\le1/N$。因 $\alpha$ 无理，这些 $m$ 随 $N\to\infty$ 不能保持有界。沿这样的半径 $W$ 趋近零，连续性使附近有正测度的频带仍可任意接近零。可在其上取归一的相位频谱，所有数据范数却趋近零；因此没有覆盖全频的下界。$\square$

这一区别决定了如何选择实验参数：有用的是在希望读出的频带内控制 $W$ 的最小值，不只是避免梯度公式里的分母刚好为零。上面的高频反例是近轴数学模型的无界频域性质；现实光路的有限孔径和空间采样本来就会限制所讨论的频带。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　一张照片里的振幅和相位会相消。** 在一个给定频率，设 $\sin\chi$ 和 $\cos\chi$ 都不为零。构造不全为零的两个系数 $\widehat a,\widehat\varphi$ 使单幅一阶强度为零；再说明在反距离读数中发生了什么。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　两张照片离得不等远。** 将差额取在 $h$ 与 $-h'$，其中 $h,h'>0$。推导归一到四分之一后振幅与相位的两个乘子。令 $h'=h+\delta$，给出振幅泄漏乘子相对 $\delta$ 的首项。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　差分相位可以变号。** 分别取 $\theta=\pi/2,\pi,3\pi/2$，求 (34.3) 的恢复比例。再设 $0<|\xi|\le R$，给出使所有恢复比例至少为 $1-\eta$ 的一个充分条件（$0<\eta<1$）。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　无理距离比也有近盲点。** 取 $h_2=\sqrt2\,h_1$、$w_1=w_2=1$。设整数 $p_m,q_m$ 由 $(1+\sqrt2)^m=p_m+q_m\sqrt2$ 给出。找出一列半径令第一组乘子为零、第二组乘子趋于零。与 $h_2=2h_1$ 的情形比较。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　只用一组距离时，怎样在第一带内等化两端。** 在 $0<r_{\min}<r_{\max}$ 的连续环带，要求最大的 $\theta$ 严格小于 $\pi$。求在此范围最大化 $\inf_\xi|\sin\theta|$ 的 $h$，并证明最差频率出现在两端，且最优时两端同样差。

</div>

[查看习题解答](SOLUTIONS.md#第三十四章)
