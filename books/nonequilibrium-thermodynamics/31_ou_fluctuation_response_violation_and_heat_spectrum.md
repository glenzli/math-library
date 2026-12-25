# 第三十一章　同一团高斯分布，为什么测量涨落和轻推一下能看出它在发热

前两章在稳态高斯椭圆里加入环流，分布本身一动不动，而路径倒放和时间平均已经发生变化。本章换成两种更接近实验的读数：先记录自发涨落，再加一支很轻的周期外力，看系统怎样响应。若系统和单一热浴在平衡，两种读数在每个频率上配得起来；否则，把它们的差在频带上积分，恰好得到流向热浴的能量率。做这个计算的一个关键是，不能把布朗轨迹的速度当成逐时刻存在的普通随机变量。

## 31.1　把耗散写成稳态平均功率

设 $A$ 是实 $d\times d$ 矩阵，所有本征值的实部严格为正。取单位迁移率和温度 $T>0$（$k_B=1$），以 $\mathsf I$ 为单位矩阵。过程为
$$
 dX_t=-A X_t\,dt+h(t)\,dt+\sqrt{2T}\,dW_t .
 \tag{31.1}
$$
研究自发涨落时令 $h=0$，从零均值稳态出发。外力 $h$ 是用来定义响应的小扰动；这里系统线性，因此均值响应正好是线性的。记稳态协方差为 $C$，则
$$
 AC+CA^\top=2T\mathsf I,\qquad
 C=2T\int_0^\infty e^{-As}e^{-A^\top s}\,ds .
 \tag{31.2}
$$
这是第二十九章的 $D=T\mathsf I$ 特例。若起初由单热浴的正定迁移率描述，可先用它的平方根变换坐标；这里的各坐标都是时间反演时不变的配置量，不纳入动量。

在对称（Stratonovich）约定下，每单位时间经坐标 $i$ 传进热浴的平均能量定义为
$$
 J_i=\frac1t\,\mathbb E\int_0^t F_i(X_s)\circ dX_{s,i},
 \qquad F(x)=-Ax,\quad t>0 .
$$
将它改成 Itô 积分，校正项为 $T\,\partial_i F_i\,dt$，噪声鞅平均为零。稳态使余下的期望不随 $s$ 变，故
$$
 J_i=(ACA^\top)_{ii}-T A_{ii},\qquad
 J=\sum_i J_i=\operatorname{tr}(ACA^\top)-T\operatorname{tr}A.
 \tag{31.3}
$$
若记 $Q=AC-T\mathsf I$，则 $Q^\top=-Q$，将 $A=(T\mathsf I+Q)C^{-1}$ 代入并用对称矩阵与反对称矩阵的乘积迹为零，得到 $J=\operatorname{tr}(QC^{-1}Q^\top)\ge0$。因此 $J/T$ 正是 (29.5) 的稳态熵产生率。这里只要求总耗散非负，尚不能据此判定每一个 $J_i$。

## 31.2　频域做差以前，要处理速度中的白噪声

采用 $\widehat f(\omega)=\int e^{i\omega t}f(t)\,dt$，于是时间微分对应 $-i\omega$。小外力到位置均值的传递为
$$
 G(\omega)=(A-i\omega\mathsf I)^{-1}
            =\int_0^\infty e^{-As}e^{i\omega s}\,ds .
$$
由同一个传递作用在白噪声上，位置的双边功率谱矩阵为 $S_X=2TGG^\dagger$，$\dagger$ 是复共轭转置。可用稳态随机积分核及 Fourier–Plancherel 验证，不需要用有限差分去构造一个点态速度。

把速度理解为轨迹的分布导数，响应和谱分别为
$$
 R_v(\omega)=-i\omega G(\omega)=\mathsf I-AG(\omega),
 \qquad S_v(\omega)=\omega^2 S_X(\omega)=2T R_vR_v^\dagger .
 \tag{31.4}
$$
$R_v$ 中的 $\mathsf I$ 对应外力一加上去、过阻尼的形式速度立刻直接变化；与之相伴，速度谱有不衰减的白噪声背景。平衡时的比较式是 $S_v=T(R_v+R_v^\dagger)$。记录逐坐标的偏离
$$
 \Delta_i(\omega)=(S_v(\omega))_{ii}
                   -2T\operatorname{Re}(R_v(\omega))_{ii}.
 \tag{31.5}
$$
平衡标量模式 $A=a>0$ 时，$R_v=-i\omega/(a-i\omega)$，确有 $|R_v|^2=\operatorname{Re}R_v$，故两读数在每个频率完全吻合。

## 31.3　逐频差额的积分就是热率

**定理 31.1（线性稳态的 Harada–Sasa 等式）。** 在 (31.1) 的单热浴、零均值稳态下，对每个坐标皆有
$$
           J_i=\int_{\mathbb R}\Delta_i(\omega)\frac{d\omega}{2\pi}.
 \tag{31.6}
$$
以相同宽频带将两读数先相减，积分绝对收敛。不能将两项各自积分到无穷后再相减。

**证明。** 由 (31.4) 展开乘积并减去响应，在对角线上得到
$$
 \Delta_i(\omega)=2T\left[
       (AGG^\dagger A^\top)_{ii}-\operatorname{Re}(AG)_{ii}\right].
 \tag{31.7}
$$
在无穷远 $G=i\mathsf I/\omega+O(\omega^{-2})$，因为 $A$ 实，第二项的实部也为 $O(\omega^{-2})$；第一项有同一衰减。近零频时 $A$ 可逆，两项连续，所以对角偏离可积。

Plancherel 应用于因果矩阵核 $\mathbf 1_{s>0}e^{-As}$ 的各项，给 $2T\int GG^\dagger\,d\omega/(2\pi)=C$。另一方面，$2\operatorname{Re}(AG)_{ii}$ 是实偶核 $s\mapsto(Ae^{-A|s|})_{ii}$ 的 Fourier 变换，其变换可积且原核在零连续，因此 Fourier 反演给 $\int\operatorname{Re}(AG)_{ii}\,d\omega/(2\pi)=A_{ii}/2$。将两项送进 (31.7) 正好还原 (31.3)。$\square$

[Harada 与 Sasa 的原始论文](https://doi.org/10.1103/PhysRevLett.95.130602)考察更一般的 Langevin 模型。上面的证明只依赖线性稳定性和单热浴的归一化，也显示为什么海量高频噪声不会在热率里直接发散：物理上被配对的高频项应先相消。若速度含有恒定漂移，需区分均速功率和零均值的协方差谱；这里选择的是均值固定为零的稳态，不另加漂移项。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　两个漂移部分为何只剩环流耗能。** 从 $A=(T\mathsf I+Q)C^{-1}$ 和 $Q^\top=-Q$ 重做 (31.3) 的迹化简，验证 $J=\operatorname{tr}(QC^{-1}Q^\top)$。如果只取一个对角元，哪一步不能照搬？

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　一阶阻尼器没有频谱账差。** 令 $d=1,A=a>0$，分别求 $R_v,S_v,\Delta_1$ 及热率 $J_1$。再解释为什么不能用 $\int S_v$ 单独估温和能量。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　旋转 OU 的温度不变，热率仍可以变。** 在二维令 $A=a\mathsf I+b\begin{pmatrix}0&-1\\1&0\end{pmatrix}$、$a>0$。求 $C,J_1,J_2$ 和总熵产生率，比较它们在 $b=0$ 与 $b\ne0$ 的差。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　有多少高频热率被截掉。** 固定一个稳定实矩阵 $A$，从 (31.7) 证明对角偏离是 $O(\omega^{-2})$，从而得到对称观测带 $|\omega|\le B$ 的积分截断误差为 $O(B^{-1})$。在不知道偏离符号时，这个界能否保证截断值一定从下方逼近？

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　平均位置的响应怎样变成速度的瞬时响应。** 从 $\mathbb E X_t=\int_{-\infty}^t e^{-A(t-s)}h(s)\,ds$ 对 $t$ 微分，在时域求速度响应核。核的哪部分对应 (31.4) 的 $\mathsf I$？解释若把这部分漏掉，算 (31.6) 时会遇到什么后果。

</div>

[查看习题解答](SOLUTIONS.md#第三十一章)
