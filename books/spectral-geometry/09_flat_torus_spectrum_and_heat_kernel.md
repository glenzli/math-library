# 第九章　平直环面的频率与热核

把矩形的两组对边分别接起来。原来抵达边界就要反射、或在边界上降为零的振动，现在会从对面继续传播。整个空间没有边界，任一点附近仍然像平面。为什么谱计数能认出它的体积，却不能仅凭这个主项区分不同的长宽？为什么很短的热时间几乎察觉不到接缝，但时间拉长之后又能看出哪一边较长？

这一次用同一组 Fourier 模态从两个方向回答。逐个数模态，得到 Weyl 主项；把每种模态的热衰减加起来，又能把热核写成若干欧氏高斯核的叠加。两种表达各有所长：较长时间宜看最低频率，较短时间宜看不穿接缝的那一项。

## 9.1 平直环面的 Fourier 谱

取正整数 $d$，令 $\mathbf L=(L_1,\ldots,L_d)$，每个 $L_j>0$。本章只讨论直角接合的平直环面
$$
T_{\mathbf L}=\prod_{j=1}^d(\mathbb R/L_j\mathbb Z),\qquad V=\prod_{j=1}^d L_j.
$$
第 $j$ 个坐标 $x_j$ 的单位是长度；它可加上任意整数倍的 $L_j$ 而不改变环面上的点。记 $dx$ 为降到环面上的欧氏体积，其总量是 $V$，不把它归一成概率测度。$d=1$ 就是第一章的圆；$d=2$ 时这里的平直度量来自矩形接合，而不是从三维空间中常见的圆环面继承度量。

本章与下一章统一用非负算子 $A=-\operatorname{div}_g\operatorname{grad}_g$。在有局部度量矩阵 $(g_{ij})$、逆矩阵 $(g^{ij})$ 的坐标里，
$$
Au=-\frac{1}{\sqrt{\det g}}\sum_{i,j=1}^d
\partial_{x_i}\!\left(\sqrt{\det g}\,g^{ij}\partial_{x_j}u\right). \tag{9.1}
$$
这是梯度的坐标分量 $\sum_jg^{ij}\partial_{x_j}u$ 与体积密度 $\sqrt{\det g}$ 的散度公式。紧空间无边界时，光滑函数的分部积分给出
$\langle Au,v\rangle=\int\langle\operatorname{grad}_g u,\operatorname{grad}_g v\rangle_g\,d\operatorname{vol}_g$，内积在线性第一变量的约定下对第二变量取共轭。对 $T_{\mathbf L}$，式（9.1）退化为 $A=-\sum_j\partial_{x_j}^2$；也可在基本矩形上对每个坐标分部积分，成对的面项由周期性抵消。

**引理 9.1（用一组完备模态确定算子）。** 设紧无边界空间上的 $A$ 有光滑正交归一基 $(e_\alpha)_\alpha$，满足 $Ae_\alpha=\lambda_\alpha e_\alpha$、$\lambda_\alpha\ge0$，且任何有限阈值之下只有有限个指标。则从光滑函数出发取闭包，得到 $L^2$ 上的自伴算子，谱恰为这些值；相同值的重数等于对应指标数。

**证明。** 通过取 $L^2$ 系数，把算子写成乘子 $c_\alpha\mapsto\lambda_\alpha c_\alpha$，自然定义域为 $\sum_\alpha\lambda_\alpha^2|c_\alpha|^2<\infty$。这一乘子是闭的；对伴随定义逐个测试坐标向量可见，伴随在同一自然定义域上作同样的乘法，因而它自伴。有限模态的线性组合是光滑的，并在此定义域的图范数下稠密，因为可分别截断 $\sum|c_\alpha|^2$ 与 $\sum\lambda_\alpha^2|c_\alpha|^2$ 的尾部。对任意光滑 $u$，由分部积分可得 $\langle Au,e_\alpha\rangle=\lambda_\alpha\langle u,e_\alpha\rangle$，所以光滑算子包含在这个乘子内；两边夹逼说明其闭包等于乘子。

若复数 $z$ 不是列出的谱值，假设保证它到所有谱值的距离有正下界。逐坐标除以 $\lambda_\alpha-z$ 在 $L^2$ 中有界，并映到乘子的定义域，因为 $\lambda_\alpha/(\lambda_\alpha-z)=1+z/(\lambda_\alpha-z)$ 也一致有界。这给出 $A-z$ 的逆。若 $z$ 是列出的值，则它的特征空间正是该值所对应坐标的线性包，结论成立。

**定理 9.2（环面的完整谱）。** 令整数波数 $\mathbf n=(n_1,\ldots,n_d)\in\mathbb Z^d$，它对应的实际频率向量记为
$$
\boldsymbol{\xi}_{\mathbf n}=\left(\frac{2\pi n_1}{L_1},\ldots,\frac{2\pi n_d}{L_d}\right).
$$
则一组归一模态与对应特征值为
$$
e_{\mathbf n}(x)=V^{-1/2}\exp(i\boldsymbol{\xi}_{\mathbf n}\cdot x),
\qquad
\lambda_{\mathbf n}=|\boldsymbol{\xi}_{\mathbf n}|^2. \tag{9.2}
$$
每个 $\mathbf n$ 各贡献一次；零值只对应 $\mathbf n=0$。第一个正特征值是 $(2\pi/L_{\max})^2$，其中 $L_{\max}=\max_j L_j$，重数等于达到 $L_{\max}$ 的坐标个数的两倍。

**证明。** 对坐标 $x_j$ 加 $L_j$，指数只增 $2\pi i n_j$。在基本矩形上积分可得两两正交以及给出的归一常数。第一章的一维周期 Fourier 基在每个坐标完备，逐方向取 Fourier 系数，或使用乘积 $L^2$ 空间的张量基，可得式（9.2）的完备性。逐坐标求两次导数得到给定的本征值。若 $\lambda_{\mathbf n}\le\Lambda$，则各 $|n_j|\le L_j\sqrt\Lambda/(2\pi)$，故能应用引理 9.1。

对非零 $\mathbf n$，至少一个非零坐标贡献 $(2\pi/L_j)^2$ 或更多。要达到最小值，必须恰有一个坐标为 $\pm1$、该坐标的周期取最大值。实函数计算不因此丢掉一半的重数：每对 $\mathbf n,-\mathbf n$ 贡献一个实余弦和一个实正弦。

## 9.2 频率格点的计数渐近

记 $N_{T_{\mathbf L}}(\Lambda)$ 为不超过 $\Lambda$ 的谱值个数，按重数计。与开立方体不同，环面中的波数有正有负，也可以有零分量；并不需要先取某个象限再补回边缘。

**命题 9.3（平直环面的 Weyl 主项）。** 固定 $d$ 和 $\mathbf L$，当 $\Lambda\to\infty$ 时，
$$
N_{T_{\mathbf L}}(\Lambda)
=\frac{\omega_d V}{(2\pi)^d}\Lambda^{d/2}
+O_{\mathbf L,d}\big((1+\sqrt{\Lambda})^{d-1}\big), \tag{9.3}
$$
其中 $\omega_d$ 是欧氏单位 $d$ 球的体积。

**证明。** 在频率空间中，以每个 $\boldsymbol{\xi}_{\mathbf n}$ 为中心画边长为 $2\pi/L_j$ 的直角盒。盒子的内部两两不交，分割整个空间到边界零测集；每盒体积为 $(2\pi)^d/V$，从中心到任一点的距离不超过 $\delta=\sqrt{\sum_j(\pi/L_j)^2}$。记 $\rho=\sqrt\Lambda$。把中心在半径 $\rho$ 球内的盒取并，这个并包含半径 $(\rho-\delta)_+$ 的球到零测集，并包含于半径 $\rho+\delta$ 的球：前一个方向取包含所给点的盒，后一个方向用三角不等式。比较体积并展开 $\omega_d(\rho\pm\delta)^d$，得到式（9.3）。

各周期在主项中只通过乘积 $V$ 出现。这并不表示各周期只影响误差一个数。譬如正方形与拉长一边、缩短另一边的同面积矩形具有同一主项，但由定理 9.2 可见它们的第一正特征值已经不同。

## 9.3 热核的 Fourier 表达与镜像和

令 $t>0$。由式（9.2），初始值 $f\in L^2$ 的第 $\mathbf n$ 个 Fourier 系数在热方程 $\partial_t u=-Au$ 下乘以 $e^{-t\lambda_{\mathbf n}}$。这些乘子绝对值不超过一，并在 $t\downarrow0$ 时逐项趋于一，所以按 Parseval 与控制收敛得到 $u(t)\to f$ 于 $L^2$。正时间内，任意固定次的空间和时间求导只增加频率的多项式因子，仍由高斯衰减控制。

**定理 9.4（环面热核的谱表示与叠加表示）。** 对 $x,y\in T_{\mathbf L}$，任取它们在 $\mathbb R^d$ 的代表元，并记周期位移 $\mathbf L\mathbf m=(L_1m_1,\ldots,L_dm_d)$。热方程相对于体积 $dy$ 的积分核为
$$
\begin{aligned}
K_{\mathbf L}(t;x,y)
&=\frac1V\sum_{\mathbf n\in\mathbb Z^d} e^{-t|\boldsymbol{\xi}_{\mathbf n}|^2}
   e^{i\boldsymbol{\xi}_{\mathbf n}\cdot(x-y)}\\
&=(4\pi t)^{-d/2}\sum_{\mathbf m\in\mathbb Z^d}
  \exp\left(-\frac{|x-y+\mathbf L\mathbf m|^2}{4t}\right).
\end{aligned} \tag{9.4}
$$
两式在正时间局部一致收敛。核为正，且对 $y$ 积分为一。

**证明。** 将 $e^{-t\lambda_{\mathbf n}}e_{\mathbf n}(x)\overline{e_{\mathbf n}(y)}$ 求和，即得第一行。乘高斯因子的级数对 $x,y$ 一致绝对收敛，积分时可逐项交换，因为环面体积有限，$L^2$ 函数也是 $L^1$ 函数。得到的就是前述按系数定义的热演化。

令 $G_t(z)=(4\pi t)^{-d/2}e^{-|z|^2/(4t)}$，并令 $u=x-y$。第二行中的 $\sum_{\mathbf m}G_t(u+\mathbf L\mathbf m)$ 是周期函数；更换代表元只重排求和。对 $u$ 在一个有界基本区域、$t$ 在任意正的闭有界区间，远处各项被 $Ce^{-c|\mathbf m|^2}$ 控制，其中 $C,c>0$ 可固定。故该函数连续，可以扫描全部移位的基本矩形来算它的 Fourier 系数：
$$
\frac1V\int_{\prod_j[0,L_j)}\sum_{\mathbf m} G_t(u+\mathbf L\mathbf m)
\,e^{-i\boldsymbol{\xi}_{\mathbf n}\cdot u}\,du
=\frac1V\int_{\mathbb R^d}G_t(z)e^{-i\boldsymbol{\xi}_{\mathbf n}\cdot z}\,dz.
$$
这里绝对可积，且周期位移不改变指数。最后的积分等于 $e^{-t|\boldsymbol{\xi}_{\mathbf n}|^2}/V$。具体地，一维的归一高斯 $\rho_t(s)=(4\pi t)^{-1/2}e^{-s^2/(4t)}$ 有 $\rho_t'(s)=-s\rho_t(s)/(2t)$。由积分下求导并对 $s$ 分部积分，$I(\xi)=\int_{\mathbb R}\rho_t(s)e^{-i\xi s}\,ds$ 满足 $I'(\xi)=-2t\xi I(\xi)$，而 $I(0)=1$。各坐标相乘便得所需积分。两条连续函数具有全部相同的 Fourier 系数，故先在 $L^2$ 意义下相等，再由连续性得逐点相等。第二行各项为正，第一行积分后只余零频项；这分别证明正性与积分归一。

式（9.4）中，$\mathbf n$ 选择一种振动模式，$\mathbf m$ 则选择同一个点在覆盖空间中的一个周期像。两个下标虽然都跑遍整数向量，求和的含义并不相同。特别在 $x=y$ 时，所有不为零的周期位移都有正长度。

**推论 9.5（短时误差与长时谱隙）。** 令 $L_{\min}=\min_j L_j$。则
$$
Z_{T_{\mathbf L}}(t)
=\frac{V}{(4\pi t)^{d/2}}
\left(1+O_{\mathbf L,d}\!\left(e^{-L_{\min}^2/(4t)}\right)\right)
\quad(t\downarrow0). \tag{9.5}
$$
记 $\lambda_{\mathrm{gap}}>0$ 为第一个正特征值，$m_{\mathrm{gap}}$ 为其重数，$\lambda_{\mathrm{next}}$ 为下一个不同的正特征值，则
$$
Z_{T_{\mathbf L}}(t)=1+m_{\mathrm{gap}}e^{-t\lambda_{\mathrm{gap}}}
+O_{\mathbf L,d}\!\left(e^{-t\lambda_{\mathrm{next}}}\right)
\quad(t\to\infty). \tag{9.6}
$$

**证明。** 将式（9.4）在对角线上沿环面体积积分，第一行给热迹，第二行给
$$
Z_{T_{\mathbf L}}(t)=\frac{V}{(4\pi t)^{d/2}}\sum_{\mathbf m\in\mathbb Z^d}
e^{-|\mathbf L\mathbf m|^2/(4t)}.
$$
其中 $\mathbf m=0$ 的项等于一。固定 $t_0>0$，对 $0<t\le t_0$，其余每项除以 $e^{-L_{\min}^2/(4t)}$ 后不超过 $\exp(-(|\mathbf L\mathbf m|^2-L_{\min}^2)/(4t_0))$，这些上界可求和，得式（9.5）。它不仅给出体积主项，还说明归一化热迹在本模型下没有非零正幂次修正。长时用原谱和：取出零值和首个正值。其余各项之和对 $t\ge1$ 至多为 $e^{-t\lambda_{\mathrm{next}}}$ 乘以 $\sum_{\lambda_{\mathbf n}\ge\lambda_{\mathrm{next}}}e^{-(\lambda_{\mathbf n}-\lambda_{\mathrm{next}})}$，后者有限，得式（9.6）。

**例题 9.6（同面积不等谱）。** 比较 $T_{(1,1)}$ 与 $T_{(2,1/2)}$，并求长时极限
$$
\lim_{t\to\infty}\frac{Z_{T_{(1,1)}}(t)-1}{Z_{T_{(2,1/2)}}(t)-1}.
$$

**解。** 两者的面积同为一，故短时热迹共同以 $1/(4\pi t)$ 为主项。第一正特征值分别为 $4\pi^2$（重数 $4$）和 $\pi^2$（重数 $2$），故并不等谱。由式（9.6），商与 $2e^{-3\pi^2t}$ 渐近等价，因此极限为零。

以上关于环面 Fourier 谱的背景可参阅 [Canzani 的 Laplace 算子讲义 §5.2](https://www.math.stonybrook.edu/~bishop/classes/math638.F20/Canzani_Laplacian_Notes.pdf#page=51)。这里的热迹精确余项来自平直周期高斯，不能直接移到弯曲流形；下一章将看到一个非零的常数修正。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1**　求 $T_{(2,1)}$ 的前三个不同正特征值及其重数。再求 $N_{T_{(2,1)}}(5\pi^2)$，注意计入零值及门槛处的值。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2**　令整数 $q\ge2$，把第一周期从 $L_1$ 改为 $qL_1$，其他周期不变，得 $\widetilde T$。自然投影 $p:\widetilde T\to T_{\mathbf L}$ 把第一坐标按模 $L_1$ 识别。证明 $f\mapsto q^{-1/2}f\circ p$ 是到 $\widetilde T$ 上第一坐标平移 $L_1$ 不变的 $L^2$ 子空间的酉同构，并说明该子空间上的谱怎样从 $\widetilde T$ 的波数中挑出来。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3**　证明对环面上任意光滑零均值函数 $u$，有
$$
\int_{T_{\mathbf L}}|u|^2\,dx
\le \left(\frac{L_{\max}}{2\pi}\right)^2
\int_{T_{\mathbf L}}|\operatorname{grad}u|^2\,dx.
$$
证明系数最佳，并在实值和复值两种情况下描述等号。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4**　令 $r_{\min}$ 为达到最短周期 $L_{\min}$ 的坐标个数。求极限
$$
\lim_{t\downarrow0}e^{L_{\min}^2/(4t)}
\left(\frac{(4\pi t)^{d/2}}{V} Z_{T_{\mathbf L}}(t)-1\right).
$$
说明这一次为什么不只得到一个有界性估计。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5**　在二维矩形平直环面这一族里，证明完整 Laplace 谱唯一确定两个周期组成的无序对。若只知道 Weyl 首项而不知道低频，给出不能作此恢复的一组具体例子。

</div>
