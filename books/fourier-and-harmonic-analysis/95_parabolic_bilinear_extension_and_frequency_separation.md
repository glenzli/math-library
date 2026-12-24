# 第九十五章 抛物线双线性延拓、频率分离与加权精确恒等式

上一章的时空估计把三个一维抛物线频率合并，卷积密度变为常数。只合并两个一维频率时，Jacobian 在两频率相遇处退化；恰当地分离频带，或为时空乘积加上适当的抛物型 Fourier 权重，都能消除这一退化。本章采用上一章非归一化 $E=E_1$。时空乘积的频谱保存了两频率的和与平方和，因此可以把频率间距直接从时空变量中恢复出来；这也是本章采用抛物型而非普通各向同性导数的原因。

## 95.1 一对频率怎样确定时空频率

设 $\xi,\eta\in\mathbb R$，定义
$$
S(\xi,\eta)=(s,\tau)=(\xi+\eta,\xi^2+\eta^2).
$$
则 $2\tau-s^2=(\xi-\eta)^2$，故当 $\tau>s^2/2$ 时，唯一的有序逆（$\xi<\eta$）为
$$
a(s,\tau)=\frac{s-\sqrt{2\tau-s^2}}{2},\qquad
b(s,\tau)=\frac{s+\sqrt{2\tau-s^2}}{2}.
$$
在半平面 $\xi<\eta$ 上，Jacobian 的绝对值为 $2(\eta-\xi)>0$，因此它是到开域 $\tau>s^2/2$ 的光滑双射。另一半平面给出交换后的逆；对角线为零 Lebesgue 测度，故推前在 $\tau=s^2/2$ 上没有原子或其他奇异部分。

若 $f,g$ 为 Schwartz 函数，乘积 $Ef\,Eg$ 是有限复测度 $(f\sigma_1)*(g\sigma_1)$ 的非归一化逆 Fourier 变换。分开两半平面换元，推出其密度
$$
M_{f,g}(s,\tau)=\frac{f(a)g(b)+f(b)g(a)}{2(b-a)}1_{\{\tau>s^2/2\}} .
$$
分母在边界附近趋于零；不过 $M_{f,g}\in L^1$，可从推前测度的总变差界 $\|f\|_1\|g\|_1$ 看出。$L^1$ 密度并不保证产品属于时空 $L^2$。

## 95.2 频率区间分离时的精确公式

**定理（双线性分离恒等式）。** 若 $I,J$ 是不相交有界区间，$I$ 在左且 $\operatorname{dist}(I,J)=\delta>0$，而 $f,g\in L^2$ 分别支撑在 $I,J$，则
$$
\|Ef\,Eg\|_{L^2_{x,t}}^2=2\pi^2\int_I\int_J \frac{|f(\xi)|^2|g(\eta)|^2}{\eta-\xi}\,d\eta\,d\xi .
$$
特别
$$
\|Ef\,Eg\|_2\le\sqrt2\pi\,\delta^{-1/2}\|f\|_2\|g\|_2.
$$

证明：有界支撑的 $L^2$ 函数也是 $L^1$，故上节公式仍适用。只有频率 $\xi\in I,\eta\in J$ 的一项可出现，$M_{f,g}$ 密度为 $f(\xi)g(\eta)/(2(\eta-\xi))$。换元
$$
\int |M_{f,g}|^2\,ds\,d\tau=\frac12\int_I\int_J\frac{|f(\xi)|^2|g(\eta)|^2}{\eta-\xi}\,d\eta\,d\xi,
$$
右边有限。Plancherel 乘以 $(2\pi)^2$ 就是所需恒等式，且 $\eta-\xi\ge\delta$ 给出界。证毕。

若相距约 $\delta$ 的两频带还满足 $\eta-\xi\le C\delta$，则该双线性范数平方同时至少为 $2\pi^2(C\delta)^{-1}\|f\|_2^2\|g\|_2^2$。更一般地，若要求对所有分离距离至少 $\delta$ 的有界区间统一成立，$\sqrt2\pi$ 是最佳系数：取 $I=[-\epsilon,0]$、$J=[\delta,\delta+\epsilon]$，两边 $L^2$ 单位范数，则 $\delta\le\eta-\xi\le\delta+2\epsilon$，令 $\epsilon\downarrow0$ squeeze 得平方范数趋于 $2\pi^2/\delta$。最佳常数一般无需被某个非零普通函数达到。

这里的几何意义是两段抛物线切向量 $(1,2\xi)$ 与 $(1,2\eta)$ 的行列式恰等于 $2(\eta-\xi)$。频率相隔越远，映到同一时空频率的压缩越小，双线性相互作用的 $L^2$ 范数越小。

## 95.3 不分离时的分数阶抛物型权重

定义时空 Fourier 坐标中的权重
$$
w(s,\tau)=(\tau-s^2/2)_+^{1/4}.
$$
对 $Ef\,Eg$，这里的加权导数 $\mathcal D(Ef\,Eg)$ 定义为 $wM_{f,g}$ 的非归一化逆 Fourier 变换；下面证明 $wM_{f,g}\in L^2$，因此这一构造不需要一般分布与非光滑函数相乘的规则。对紧支撑或 Schwartz 输入，它对应 Fourier 乘子 $w$。一般 $L^2$ 输入由双线性连续延拓定义。

**定理（精确加权双线性范数）。** 对任意 $f,g\in L^2(\mathbb R)$，
$$
\|\mathcal D(Ef\,Eg)\|_2^2=\sqrt2\pi^2\left(\|f\|_2^2\|g\|_2^2+|\langle f,g\rangle|^2\right).
$$
其中 $\langle f,g\rangle=\int f\overline g$。特别 $f=g$ 时给出 $2\sqrt2\pi^2\|f\|_2^4$。

证明：先取 Schwartz 输入。令 $a<b$，$r=b-a$，则 $\tau-s^2/2=r^2/2$，所以 $w^2=r/\sqrt2$。根据密度公式与 Jacobian，
$$
\begin{aligned}
\int |wM_{f,g}|^2\,ds\,d\tau
&=\frac1{2\sqrt2}\int_{a<b}|f(a)g(b)+f(b)g(a)|^2\,da\,db\\
&=\frac1{4\sqrt2}\int_{\mathbb R^2}|f(a)g(b)+f(b)g(a)|^2\,da\,db\\
&=\frac1{2\sqrt2}\left(\|f\|_2^2\|g\|_2^2+|\langle f,g\rangle|^2\right).
\end{aligned}
$$
第二行利用被积函数交换对称；第三行展开平方并由 Fubini 识别交叉项。乘 $(2\pi)^2$ 即为所求常数。利用 Cauchy–Schwarz 可知该双线性映射有界；对 $L^2$ 逼近序列 $f_n,g_n$，写差为 $\mathcal D(E(f_n-f_m)Eg_n)+\mathcal D(Ef_m E(g_n-g_m))$，有界性使之 Cauchy。定义延拓后右端范数与内积连续，精确恒等式保留。证毕。

当两频带分离时，$\mathcal D$ 在乘积频域上大小约为 $\delta^{1/2}$，恰好抵消上一节的 $\delta^{-1/2}$ 损失。若频带重叠，$\sqrt2\pi^2|\langle f,g\rangle|^2$ 描述交换两频率的相干项：不能按两半平面的能量独立相加而漏掉这一干涉。

## 95.4 共频退化、尺度与未加权反例

若取非零 $f=g$（例如 $f=1_{[0,1]}$），上式未加权的密度公式变为 $f(a)f(b)/(b-a)$；其平方积分经 Jacobian 变为 $2\int_{a<b}|f(a)|^2|f(b)|^2/(b-a)\,da\,db$。在例子的 $a\in[1/4,1/2]$、$0<b-a<1/4$ 上，这个积分发散。因而 $(Ef)^2\notin L^2(\mathbb R^2)$，也就是说 $Ef\notin L^4(\mathbb R^2)$。如果取非零连续 Schwartz $f$，找一小区间 $|f|\ge c>0$，同理得发散。此处使用的是 Plancherel 的逆向唯一性：若乘积属于 $L^2$，其分布 Fourier 变换必由 $L^2$ 函数表示，但已有的 $M_{f,f}$ 密度不属于 $L^2$。

从尺度上也可看到为何权重选择了 $1/4$。设 $f_\lambda(\xi)=\lambda^{-1/2}f(\xi/\lambda)$，则 $Ef_\lambda(x,t)=\lambda^{1/2}Ef(\lambda x,\lambda^2t)$。乘积的 $L^2$ 范数尺度为 $\lambda^{-1/2}$；$\tau-s^2/2$ 在抛物缩放下为 $\lambda^2$ 倍，$1/4$ 次幂正好提供 $\lambda^{1/2}$。但尺度本身只给出候选权重，上一节的显式密度计算才证明其足够。

## 习题

<div data-mb-exercise="ch95-ex01">

严格计算映射 $S$ 的两支逆与 Jacobian，并推出两频率交换对称的卷积密度。

</div>
<div data-mb-exercise="ch95-ex02">

在两个有界分离区间上证明双线性恒等式和最佳统一距离常数，解释限定上界 $\eta-\xi\le C\delta$ 时的匹配下界。

</div>
<div data-mb-exercise="ch95-ex03">

对一般 Schwartz $f,g$ 推导加权精确恒等式，特别说明为何交换项产生内积模平方。

</div>
<div data-mb-exercise="ch95-ex04">

用有界支撑输入 $f=1_{[0,1]}$ 证明未加权乘积不属于 $L^2$，再证明同样结论对任何非零连续 Schwartz $f=g$ 成立。

</div>
<div data-mb-exercise="ch95-ex05">

证明加权乘积可唯一双线性延拓到一般 $L^2\times L^2$，核对 $f,g$ 正交或相等时的两个常数，并用抛物缩放说明其尺度不变性。

</div>

[本章习题解答](SOLUTIONS.md#第九十五章)
