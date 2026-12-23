# 第二十三章　整条谱取几何平均，为什么就是下一步剩下的误差

第[二十一章](21_levinson_durbin_and_partial_autocorrelations.md)每多给一期过去，就能用一次递推更新预测误差；第[二十二章](22_stable_ar_maximum_entropy_extension.md)又把同一个有限阶误差写成补全谱的平均对数。若允许看任意久的过去，能否不把递推一步步跑到无穷远，直接从真实的谱读出最后的误差？可以，但“平均”必须是几何平均，而且谱线与连续谱的作用不同。一条振荡谱线可以贡献不少方差，却不一定给下一步添任何新的不确定性。本章把这两个现象归结成一个具体的多项式逼近问题。

## 23.1　时间上的线性残差，频率上有一个固定常数项

设 $(X_t)_{t\in\mathbb Z}$ 为均值零的实值弱平稳序列，谱测度为 $\nu$，按[第五章](05_spectral_measure_and_filtering.md)令 $m(d\omega)=d\omega/(2\pi)$。将 $\nu$ 分成 $\nu=fm+\nu_{\mathrm s}$，其中 $\nu_{\mathrm s}$ 集中于某个 $m$ 零集。实序列的谱关于 $\omega\mapsto-\omega$ 对称，所以可取 $f$ 为偶函数，$\nu_{\mathrm s}$ 也对称。

令 $v_p$ 是用前 $p$ 条读数预测当前 $X_0$ 的最小均方误差，$v_\infty$ 是用闭过去空间的误差。若预测残差写成 $X_0+\sum_{j=1}^p c_j X_{-j}$，它在谱侧的平方范数为
$$
\int_{\mathbb T}|P(e^{-i\omega})|^2\,d\nu,\qquad
P(z)=1+\sum_{j=1}^p c_jz^j.
\tag{23.1}
$$
按[第六章](06_linear_prediction_and_wold.md)，$v_p$ 递减到 $v_\infty$，所以后者是所有次数、实系数且常数项为一的多项式在 (23.1) 中的下确界。常数项不能改，否则相当于不再要求残差里包含一次当前读数。

**定理 23.1（Kolmogorov–Szegő 一步预测公式）。** 在上述条件下，
$$
v_\infty=\exp\!\left(\int_{\mathbb T}\log f\,dm\right).
\tag{23.2}
$$
取 $\log0=-\infty$ 与 $e^{-\infty}=0$。因为 $\log^+ f$ 可积，积分只可能为有限实数或负无穷。奇异部分 $\nu_{\mathrm s}$ 不出现在右侧，但仍可影响任一固定的 $v_p$ 及收敛速度。

**证明。** 先证明几何平均是任何有限残差的下界，再构造越来越接近它的实系数多项式。构造中会单独压低谱的奇异部分，而不是把奇异部分从有限残差里直接删掉。

## 23.2　几何平均给下界

对 $P(0)=1$ 的多项式，分解为 $P(z)=\prod_j(1-a_jz)$。有
$$
\int_{\mathbb T}\log|1-a e^{-i\omega}|\,dm=\log\max(1,|a|).
\tag{23.3}
$$
当 $|a|<1$ 时，展开 $\log(1-az)$ 的幂级数并取实部，非恒定 Fourier 项的平均为零。当 $|a|>1$，取出因子 $|a|$ 即可归到上一种情形。边界 $|a|=1$ 只需把角度平移到 $a=1$；$\log|1-e^{-i\omega}|$ 在零点附近只有可积的对数奇性，而且径向逼近时可用常数加 $|\log|\omega||$ 支配，故积分仍为零。这里支配性来自 $|1-r e^{-i\omega}|^2=(1-r)^2+2r(1-\cos\omega)$ 对 $r\ge1/2$ 的下界。

于是 $\int\log|P|^2\,dm\ge0$。如果 $\int\log f\,dm>-\infty$，在概率测度 $m$ 下用 Jensen 不等式，
$$
\log\!\int |P|^2 f\,dm\ \ge\ \int\log f\,dm+\int\log|P|^2\,dm
\ \ge\ \int\log f\,dm.
$$
添加奇异谱的非负积分不会破坏这个下界。若 $\int\log f\,dm=-\infty$，所需下界就是零。

## 23.3　造一个因子抹平连续谱，再给奇异谱开口子

记对实偶的 $h\in L^1(m)$，圆盘上的解析积分为
$$
(\mathcal C h)(z)=\int_{\mathbb T}\frac{e^{-i\omega}+z}{e^{-i\omega}-z}h(\omega)\,m(d\omega),\qquad |z|<1.
$$
它在原点等于 $\int h\,dm$，Taylor 系数为实数。沿 $z=re^{-i\theta}$ 的实部是 Poisson 平均 $P_r*h(\theta)$，其中 $P_r(\theta)=(1-r^2)/(1-2r\cos\theta+r^2)$。Poisson 核非负、积分为一，$r\uparrow1$ 时在 $h$ 的 Lebesgue 点收敛到 $h$；对连续函数则一致收敛。后者由核在离开零点的部分一致趋零得到；前者再把差值按离零点距离分环，利用 $P_r(\theta)\le C(1-r)/((1-r)^2+\theta^2)$ 和 Lebesgue 点处的小区间平均趋零即可。

固定 $\epsilon\in(0,1]$，令 $h_\epsilon=\log(f+\epsilon)$、$\ell_\epsilon=\int h_\epsilon\,dm$。用解析函数
$$
A_\epsilon(z)=\exp\!\left(\frac{\ell_\epsilon-\mathcal C h_\epsilon(z)}2\right).
$$
它满足 $A_\epsilon(0)=1$，而 $|A_\epsilon(z)|^2\le e^{\ell_\epsilon}/\epsilon$，因为 $h_\epsilon\ge\log\epsilon$。在 $m$ 几乎处处的圆周点，$|A_\epsilon(re^{-i\omega})|^2(f+\epsilon)\to e^{\ell_\epsilon}$。由可积支配，积分也趋于这一常数：这就是在连续谱上把残差能量尽量摊平。

但 $m$ 几乎处处的结论控制不了 $\nu_{\mathrm s}$。固定大数 $T>1$，由测度正则性，可选一个对称的紧零集 $K$，使 $\nu_{\mathrm s}(K^c)\le e^{-T}$；再用开集 $U\supset K$ 将 $K$ 覆盖，令 $m(U)\le 1/T^2$，并取连续偶函数 $\chi$ 在 $K$ 上为一、在 $U$ 外为零、介于零与一。没有奇异谱时可直接用 $\chi=0$。记 $\bar\chi=\int\chi\,dm$，取
$$
B_T(z)=\exp\big(T(\bar\chi-\mathcal C\chi(z))\big).
$$
$B_T(0)=1$。圆盘上 $|B_T(z)|^2\le e^{2T\bar\chi}$，在 $K$ 上的径向极限模平方一致趋于 $e^{2T(\bar\chi-1)}$。所以这个因子能把奇异谱大部分质量所在处压小 $e^{-2T}$，只将其余频带的能量放大不超过 $e^{2/T}$。

对每个 $r<1$，函数 $z\mapsto A_\epsilon(rz)B_T(rz)$ 解析于半径大于一的圆盘，且常数项为一、系数实。截断它的 Taylor 级数，便可在单位圆上一致逼近，也在有限测度 $\nu$ 下均方逼近。令 $r\uparrow1$，由对两个因子的界得到
$$
v_\infty\le e^{2/T}\left[
e^{\ell_\epsilon}
+\frac{e^{\ell_\epsilon}}{\epsilon}
  \left(e^{-2T}\nu_{\mathrm s}(K)+\nu_{\mathrm s}(K^c)\right)
\right].
$$
具体地，连续部分用 $f\le f+\epsilon$ 与抹平后的积分；奇异部分在 $K$ 用一致的凹口上界，在 $K^c$ 用全圆上界。先固定 $\epsilon$ 让 $T\to\infty$，再令 $\epsilon\downarrow0$。因为 $\log(f+1)-\log(f+\epsilon)\ge0$ 单调增加，积分的单调收敛给 $\ell_\epsilon\downarrow\int\log f\,dm$，包括极限为负无穷的情况。与前面的下界相合，定理得证。

## 23.4　一步误差为零，并不意味着过程的读数为零

例如白噪声上叠一个不变的随机偏移，谱由常数密度 $v$ 加上一点原子组成。任一步读数方差包含随机偏移，使用所有过去后却可以把偏移准确识别，只剩白噪声方差 $v$。另一个方向，若 $f$ 有一段频带恒为零、其余频带为正，平均对数谱为负无穷，故即使没有原子，也能从无穷过去无误差地线性预测下一步。这些现象不暗示用有限窗口就足够；只要密度仍在正测度集合上为正，任一有限残差多项式在它上面的积分就非零。

若希望从谱读出的不只是最后的误差，而是**用哪些历史系数得到它**，还要辨别一个因果因子。下一章[稳定谱因子与有限窗口](24_causal_spectral_factors_and_prediction_determinants.md)在正则正谱下给可直接展开的系数，并连接到 Toeplitz 行列式。原预测公式可追溯至[Kolmogorov 的平稳序列论文](https://www.mathnet.ru/eng/im3775)。

## 习题

<div data-mb-exercise="ch23-ex01">

**练习 23.1（稳定 AR 谱的几何平均）。** 给定 $f(\omega)=s/|1-ae^{-i\omega}|^2$，其中 $s>0,a\in(-1,1)$，由 (23.2) 求无限过去的一步误差，核对用一期过去即可直接达到它的系数。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2（连续谱也能完全可预测）。** 设 $f(\omega)=2\mathbf 1_{\{|\omega|\le\pi/2\}}$，没有奇异谱。求 $v_0$ 和 $v_\infty$，并证明所有固定的 $v_p$ 都严格正。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3（随机偏移没有成为新噪声）。** 令 $\nu=v\,m+t\,\delta_0$，$v,t>0$。用 (23.2) 求 $v_\infty$；再解有限正规方程，求只观测 $p$ 期时的预测误差。解释 $t$ 对这两个答案的影响有什么不同。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4（谱只在一点熄灭）。** 设 $f=s|1-e^{-i\omega}|^2,\ s>0$。证明平均对数谱仍有限，求 $v_\infty$ 和 $v_1$。为什么它与练习 23.2 的谱在预测上不同？

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5（为两条谱线做显式凹口）。** 给定 $\nu=v\,m+t(\delta_{\omega_0}+\delta_{-\omega_0})/2$，其中 $v,t>0,\ 0<\omega_0<\pi$。取 $P_{\pm,N}(z)=1-N^{-1}\sum_{j=1}^N(e^{\pm i\omega_0}z)^j$，证明二者相乘是实系数的合法一步残差，在两原子处取零，且连续部分的残差能量趋于 $v$。

</div>
