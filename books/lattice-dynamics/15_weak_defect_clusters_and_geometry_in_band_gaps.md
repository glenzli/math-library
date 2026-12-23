# 第十五章　轻缺陷簇的指数小频隙

把同一份减重量分给几颗相邻的小球，或全部集中到一点，都会在谱带上方得到一支模态。在弱缺陷极限，两种频率都贴近带边，贴近得以至于任何有限阶的幂次展开都看不出频隙。要比较这两种配置，得先从谱参数里取对数。对数的首项只认总减重量，但再下一个有界项能分辨各点之间的距离与方向；回到原来的频隙，它就成了一个没有消失的乘法因子。

## 15.1 对数发散的常数余项

沿用[第十四章](14_finite_light_defects_and_compressed_thresholds.md)的 $t(q)$、$D(d)$ 和 $d\bar q$。取不同的固定格点 $d_1,\ldots,d_m$ 与固定正权重 $\rho_1,\ldots,\rho_m$，实际减重为 $\epsilon_j=\varepsilon\rho_j$。从现在起让 $\varepsilon\downarrow0$，并总取 $\varepsilon$ 足够小使 $\varepsilon\sum_j\rho_j<1$。记
$$
S=\sum_j\rho_j,\qquad
\mathcal D=\sum_{i,j}\rho_i\rho_jD(d_i-d_j),\qquad
g(\delta)=(8+\delta)G_\delta(0).
$$
这里 $\delta$ 是平方频率 $\lambda$ 超过带顶 $8$ 的差，不是频率 $\sqrt\lambda$ 本身的差。

**引理 15.1（对数余项有极限）。** 有与缺陷位置无关的实常数 $c_{\square}$，使
$$
G_\delta(0)=\frac1{4\pi}\log\frac1\delta+c_{\square}+o(1),
\qquad
g(\delta)=\frac2\pi\log\frac1\delta+8c_{\square}+o(1)
\quad(\delta\downarrow0).
$$

**证明。** 在原点周围取固定小圆盘 $|q|<R$。盘内 $t(q)=|q|^2+O(|q|^4)$、$t(q)\ge c|q|^2$，所以
$$
\left|\frac1{\delta+t(q)}-\frac1{\delta+|q|^2}\right|
\le \frac{C|q|^4}{(\delta+c|q|^2)(\delta+|q|^2)}
$$
在盘内一致有界，并在 $q\ne0$ 处有极限。盘外 $t$ 有正下界，也能取积分极限。留下的圆盘模型积分精确等于 $(4\pi)^{-1}\log((\delta+R^2)/\delta)$。合并三个部分得到第一个式子，且 $\delta\log(1/\delta)\to0$，给出第二个式子。本章不必算出 $c_{\square}$：只要比较同一方格上的两种缺陷，它就会抵消。

## 15.2 几何因子与模态读数

**定理 15.2（同总减重的频隙比较）。** 对充分小的 $\varepsilon$，缺陷簇只有一支带上模态，记其平方频率为 $8+\delta_{\rm cl}(\varepsilon)$。把全部减重 $\varepsilon S$ 集中在一个点，所得模态记为 $8+\delta_{\rm one}(\varepsilon)$。则
$$
-\varepsilon\log\delta_{\rm cl}(\varepsilon)\longrightarrow\frac{\pi}{2S},
\qquad
\frac{\delta_{\rm cl}(\varepsilon)}{\delta_{\rm one}(\varepsilon)}
\longrightarrow \exp\!\left(-\frac{4\pi\mathcal D}{S^2}\right).
$$
若至少有两个缺陷，极限严格小于 $1$。在第十二章的交错坐标 $v$ 里，任意两个缺陷点的本征模态读数之比趋于 $1$。

**证明。** 第十四章的有限压缩矩阵按 $\varepsilon$ 整体缩小、压缩空间不变，所以小到一定程度后有限阈值均小于 $1$，只有最高通道留下。任给固定 $\delta_0>0$，$B(8+\delta_0)\to0$；由根的严格单调性，$\delta_{\rm cl}<\delta_0$ 最终成立。单点根也同理趋边。

记 $w=(\sqrt{\rho_j})_{j=1}^m$、$e=w/\sqrt S$，并把共同因子 $\varepsilon$ 去掉：
$$
\frac{B(8+\delta)}{\varepsilon}=Sg(\delta)ee^*+C_\delta,\qquad
(C_\delta)_{ij}
=(8+\delta)\sqrt{\rho_i\rho_j}\,[G_\delta(d_i-d_j)-G_\delta(0)].
$$
第十四章的支配收敛给 $C_\delta\to C^0$，其中 $(C^0)_{ij}=-8\sqrt{\rho_i\rho_j}D(d_i-d_j)$。最高特征值 $\nu$ 由变分原理满足 $\nu=Sg+O(1)$。若把它的单位本征向量写成 $a=\alpha e+\zeta$，其中 $\zeta\perp e$，并记 $P=I-ee^*$，则
$$
(\nu I-PC_\delta P)\zeta=\alpha PC_\delta e
$$
在 $e^\perp$ 上成立。左边算子的逆范数为 $O(1/g)$，因而 $\|\zeta\|=O(|\alpha|/g)$，特别是 $\alpha\ne0$。选相位使 $\alpha>0$，得到 $\alpha=1+O(g^{-2})$；第一分量再给
$$
\nu=Sg+e^*C_\delta e+O(g^{-1}),\qquad
e^*C^0e=-8\mathcal D/S.
$$

缺陷簇本征值处 $\nu=1/\varepsilon$，单点则精确满足 $Sg(\delta_{\rm one})=1/\varepsilon$。所以
$$
Sg(\delta_{\rm cl})=\frac1\varepsilon+\frac{8\mathcal D}{S}+o(1).
$$
乘 $\varepsilon$ 并用引理 15.1 得第一式；两点配置的等式相减，公共常数消失，得到
$$
\frac2\pi\log\frac{\delta_{\rm one}}{\delta_{\rm cl}}
=\frac{8\mathcal D}{S^2}+o(1),
$$
即频隙比。只要 $d\ne0$，$1-\cos(q\cdot d)$ 就在正测集上严格为正，故两个以上不同位置且都有正权重时 $\mathcal D>0$。最后 $a\to e$ 且 $a_j=\sqrt{\varepsilon\rho_j}\,v(d_j)$；两点相除后，权重的平方根正好消去，故 $v(d_i)/v(d_j)\to1$。此结论不依赖本征模态的整体归一化。

本定理固定位置与权重后才取弱缺陷极限。让距离同时随 $\varepsilon$ 发散，或让某些权重同时消失，需要新的均匀估计，不能直接代入这里的 $o(1)$。此外，比较的是两个平方频隙；两者都趋于带边时，实际频隙等于平方频隙除以 $\sqrt{8+\delta}+\sqrt8$，故比值极限不变。

## 习题

<div data-mb-exercise="ch15-ex01">

**习题 15.1。** 两个相邻点的权重同为 $\rho>0$。和一个总减重相同的点相比，求频隙比的极限。

</div>

<div data-mb-exercise="ch15-ex02">

**习题 15.2。** 两个相邻点权重为 $\rho_1,\rho_2>0$。固定权重和，找出频隙比极限最小的分配，并说明一边权重趋零时该极限的变化。

</div>

<div data-mb-exercise="ch15-ex03">

**习题 15.3。** 四个同权缺陷放在单位方格四角。用 $D((1,1))$ 写出相对同总减重单点的频隙比极限。

</div>

<div data-mb-exercise="ch15-ex04">

**习题 15.4。** 两个缺陷分别放在 $(0,0)$ 与 $(1,0)$。对小 $\varepsilon$，原物理坐标的两处振幅同号还是反号？说明含幅度信息的比值极限为什么不需要全格点归一化。

</div>

<div data-mb-exercise="ch15-ex05">

**习题 15.5。** 两个固定配置各自取弱缺陷极限，权重和相同而几何量分别为 $\mathcal D_1,\mathcal D_2$。比较两者的平方频隙，说明位置为什么不影响对数的首项，却能改变频隙的比。

</div>
