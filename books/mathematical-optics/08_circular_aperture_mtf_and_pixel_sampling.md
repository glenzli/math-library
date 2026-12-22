# 第八章　圆孔的截止频率与像素的采样界

缩小光圈会使点的亮斑变宽，这和把像素做大有时看起来都像“图变糊了”。其实两个过程不同：圆孔改变的是连续像能留下什么条纹，像素的感光面积会再平均一次已经形成的像，像素的排列间隔最后决定我们在哪几个位置读这个平均。把三件事混成一个分辨率数字，会看不出一组细纹究竟是反差低、彻底被截掉，还是被采成了另一组方向或间距的条纹。

## 8.1 圆形瞳孔的重叠面积

采用第七章的非相干单色、傍轴模型，取 $P=\mathbf1_{\{|\boldsymbol\rho|\le R\}}$，$R>0$，$\Gamma=\lambda F$。令 $d=\Gamma|\boldsymbol\nu|$ 为 (7.1) 中两圆盘圆心的距离。两盘半径都是 $R$，面积重叠在 $d>2R$ 时为零，在 $d=2R$ 时只有一点，面积也为零。若 $0\le d<2R$，把两盘中心放在横轴的 $\pm d/2$。在重叠的右半侧，较窄的截面由左圆给出；上下以及左右对称，故总面积是
$$
4\int_{d/2}^{R}\sqrt{R^2-u^2}\,du.
$$
例如 $d=0$ 时，它就是整个圆面积。这一重叠除以 $\pi R^2$ 就是 $H$；因为实且非负，它也就是 MTF。定义无量纲频率 $\eta=|\boldsymbol\nu|/\nu_c$，其中
$$
\nu_c=\frac{2R}{\lambda F}=\frac1{\lambda N_F},\qquad N_F=\frac{F}{2R}.
$$
把积分中的 $u$ 缩放为 $Rz$，或直接取圆线的积分原函数，得到
$$
H(\boldsymbol\nu)=
\begin{cases}
\dfrac2\pi\left(\arccos\eta-\eta\sqrt{1-\eta^2}\right), & 0\le\eta\le1,\\
0,&\eta>1 .
\end{cases} \tag{8.1}
$$
这个截止属于理想无像差的非相干强度传递，可与 [亚利桑那大学 OPTI 518 讲义的圆孔传递函数](https://wp.optics.arizona.edu/jsasian/wp-content/uploads/sites/33/2016/03/OPTI518-Lecture-2-Imaging.pdf#page=21) 对照。半截止频率处的 MTF 是 $2/3-\sqrt3/(2\pi)\approx0.391$，远非“一半频率就剩一半反差”。

## 8.2 点像的第一暗环是另一个可计算的量

在像面取像点半径 $r=|\boldsymbol x|$，取 $z=2\pi Rr/\Gamma$。从圆盘的 Fourier 积分先做角向平均、再对半径积分。角平均是 $J_0$，即 $J_0(v)=(2\pi)^{-1}\int_0^{2\pi} e^{-iv\cos\vartheta}\,d\vartheta$；积分用 $(vJ_1(v))'=vJ_0(v)$。这两条标准 Bessel 恒等式可分别见 [NIST DLMF §10.9](https://dlmf.nist.gov/10.9) 与 [§10.22](https://dlmf.nist.gov/10.22)。由第七章的 $h$ 归一化，便有
$$
h(r)=\frac{2\pi}{\Gamma}\int_0^R u J_0(2\pi r u/\Gamma)\,du,\qquad
\frac{p(r)}{p(0)}=\left(\frac{2J_1(z)}{z}\right)^2 .
$$
具体地，对 $r>0$，半径积分等于 $R J_1(z)/(2\pi r/\Gamma)$，且 $h(0)=\pi R^2/\Gamma$，两者相除得振幅比 $2J_1(z)/z$，再平方即所述强度比。$z=0$ 用连续值 $1$。这就是 Airy 点像的强度剖面；这里的名称不是说函数是另一个称为 Airy 的特殊函数。

$J_1$ 的第一个正零约为 $3.83$，故点像中心到第一暗环的半径为 $r_1\simeq 1.22\,\lambda N_F$，这个数值可对照 [MIT Optics 中的第一暗环说明](https://live.ocw.mit.edu/courses/2-71-optics-spring-2009/7ccddaf7299cb68204d6be0a83e65f71_OWgogzEUC5E.pdf#page=8)。它量的是点像几何，$\nu_c$ 量的是正弦纹响应，不应拿第一暗环的半径直接当作采样间隔的定义。

## 8.3 像素先做面平均，才给出离散格点

令正方形有效感光区的边长为 $w>0$，像素中心的间距为 $\Delta_x\ge w$，两条正交轴的间距相同。把面内响应设为均匀，除以面积，那么在取格点之前的像素平均是再卷积一个
$$
b_w(\boldsymbol x)=w^{-2}\mathbf1_{[-w/2,w/2]^2}(\boldsymbol x).
$$
其频率乘子由两个一维积分相乘得
$$
\widehat b_w(\boldsymbol\nu)=\operatorname{sinc}(w\nu_1)\operatorname{sinc}(w\nu_2),
\quad \operatorname{sinc}(v)=\frac{\sin(\pi v)}{\pi v},\quad
\operatorname{sinc}(0)=1 .
$$
故连续的像素平均图的传递函数为 $H\widehat b_w$。这是频域逐点相乘，不是把 $\nu_c$ 改成某个新的光圈值。对于取样位置 $\boldsymbol x=\Delta_x\boldsymbol k$、$\boldsymbol k\in\mathbb Z^2$，频率 $\boldsymbol\nu$ 与 $\boldsymbol\nu+\boldsymbol m/\Delta_x$（$\boldsymbol m\in\mathbb Z^2$）的采样复指数完全相同，因为多出的相位是 $2\pi\boldsymbol m\cdot\boldsymbol k$。所以可以选第一 Nyquist 方框 $|\nu_1|,|\nu_2|\le1/(2\Delta_x)$ 来比较各频谱副本是否相交。

若 $\nu_c\le1/(2\Delta_x)$，真实光学通带全在这个方框内，副本内部不重合；边界的相切处在当前圆孔模型中响应为零。若 $\nu_c>1/(2\Delta_x)$，取轴向一对刚好跨过这条界的频率（正余弦下可用两种正频率），它们都可落在光学通带内且采样后不可区分；像素的 sinc 在界附近仍非零，不能自动去掉这类混叠。这个判据只说连续频带与规则采样的关系，没有包含边缘处理、噪声、去马赛克或真实镜头像差。

用普通摄影的数量级举例：取 $\lambda=0.55\,\mu\mathrm m$、$N_F=8$，则理想光学截止约 $0.227$ 周期每微米。像素间距 $4\,\mu\mathrm m$ 时轴向 Nyquist 频率是 $0.125$ 周期每微米，理想模型允许混叠；若改用 $2\,\mu\mathrm m$ 间距，Nyquist 频率升为 $0.25$，已高于理想截止。这个对比只改变采样网格，不宣称小像素能够补回镜头原来没有传到像面的对比度。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 取 $\lambda=0.50\,\mu\mathrm m$、$N_F=4$、像素间距 $\Delta_x=1\,\mu\mathrm m$。计算圆孔光学截止、轴向 Nyquist 频率与点像第一暗环半径。两条频率界相等时，该界处还有通过的光学调制吗？

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 令 $M(\eta)$ 表示式 (8.1) 在 $0<\eta<1$ 上的 MTF。算出 $M'(\eta)$ 与 $M(1/2)$，并证明截止附近 $M(\eta)\sim(8\sqrt2/(3\pi))(1-\eta)^{3/2}$。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 在固定波长和焦距下，将圆孔半径 $R$ 增为 $2R$，同时仍将强度 PSF 归一化为积分一。计算峰值 $p(0)$、第一暗环半径与光学截止各怎样变化。积分为一是否要求峰值不变？

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 设 $\nu_c>3/(5\Delta_x)$ 且 $0<w\le\Delta_x$。取两组横向余弦条纹，频率分别为 $2/(5\Delta_x)$ 与 $3/(5\Delta_x)$。证明可以为它们选取正且至多为一的输入反差，使经过光学滤波、像素平均与取样后的两组读数完全相同。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 取 $w=\Delta_x$ 且 $\nu_c>1/\Delta_x$。在像素平均后、取样前比较频率 $(1/\Delta_x,0)$ 与 $(1/(\sqrt2\Delta_x),1/(\sqrt2\Delta_x))$ 的两条测试纹。两者光学衰减相同吗？为什么经过像素平均后就不同？

</div>
