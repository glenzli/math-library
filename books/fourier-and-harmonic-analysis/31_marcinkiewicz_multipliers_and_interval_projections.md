# 第三十一章　每个频带可以有跳点，为什么乘子仍可有界

上一章的符号导数条件，很适合检查平滑的频率增益。硬切频率时，符号会在边界处突然跳变，假如只会要求导数有界，就连一扇最普通的通带也会被排除。实轴有一个额外结构：每次跳变可以看成一次半轴投影，两个半轴投影之差就是区间投影。真正需要解决的是许多区间投影能否同时控制，而不是挨个控制后把误差相加。本章用随机符号读出平方和，再把每个二进频带的有界变差写成这些投影的平均。

## 31.1 随机符号如何读出平方和

给实数或复数 $v_j$（有限族），令 $\varepsilon_j$ 独立且等概率取 $\pm1$。对任意 $p>0$ 有
$$
 c_p\left(\sum_j|v_j|^2\right)^{p/2}
 \le \mathbb E\left|\sum_j\varepsilon_j v_j\right|^p
 \le C_p\left(\sum_j|v_j|^2\right)^{p/2}.
$$

**证明（所需的 Khintchine 不等式）。** 令 $S=\sum_j\varepsilon_j v_j$，$\sigma^2=\sum_j|v_j|^2$。零方差时两边均为零。对实系数，有 $\mathbb E e^{t S}\le e^{t^2\sigma^2/2}$，由 $\cosh s\le e^{s^2/2}$ 逐项相乘得到。对实虚两部分分别用指数尾界，得复值情形的 $\mathbb P(|S|>r)\le4e^{-r^2/(4\sigma^2)}$；对尾积分求 $p$ 阶矩得上界。另一方面， $\mathbb E|S|^2=\sigma^2$，实部、虚部各自的四阶矩至多为对应二阶矩的平方乘 $3$（展开，只有成对出现的随机符号保留下来）。故 $\mathbb E|S|^4\le6\sigma^4$。将二阶矩按 $|S|<\sigma/\sqrt2$ 与其补集分开，并在后者上用 Cauchy–Schwarz，便有 $\mathbb P(|S|\ge\sigma/\sqrt2)\ge1/24$。这给出任意 $p>0$ 所需的下界。

设实轴的光滑频带 $\eta_{j,+}(\xi)=1_{\{\xi>0\}}\eta(2^{-j}\xi)$、$\eta_{j,-}(\xi)=1_{\{\xi<0\}}\eta(2^{-j}\xi)$，其中 $\eta$ 是上一章的环带函数。两类符号各在原点附近为零，所以它们都是光滑的；把算子记作 $P_{j,\pm}$. 另取配套光滑频带 $\widetilde P_{j,\pm}$，令其符号在 $\eta_{j,\pm}$ 的支集上等于一，并支撑在相应半轴的固定放大环带。所有符号选为实值。

**命题 31.1（光滑平方函数界）。** 对 $1<p<\infty$，
$$
 \left\|\left(\sum_{j,\pm}|P_{j,\pm} f|^2\right)^{1/2}\right\|_p\le C_p\|f\|_p ,
$$
且 $\widetilde P_{j,\pm}$ 的平方函数也有同样形式的上界。常数不依赖使用多少项。

**证明。** 先对有限指标族加独立的随机符号。每个频率点只属于固定有限数目的光滑频带；各符号的尺度导数在同一个界内，因而每一个符号和 $\sum\varepsilon_{j,\pm}\eta_{j,\pm}$ 都满足上一章的判据，常数与所取符号无关。对相应 $L^p$ 界取 $p$ 次幂、再平均随机符号。用上面平方和与随机矩的不等式互换读数，即得所需。配套频带同样具有有限重叠、尺度导数一致界，所以证明不变。由单调收敛可取全族。

通过 $L^2$ 配对，还能从所有频带读数重新控制 $f$。因为 $\sum_{j,\pm}\eta_{j,\pm}=1$，且配套符号在相应支集为一，对 Schwartz $f,g$，
$$
 \langle f,g\rangle=\sum_{j,\pm}\langle P_{j,\pm}f,\widetilde P_{j,\pm}g\rangle.
$$
由逐点的 $\ell^2$ Cauchy–Schwarz 及 $L^p$ 对偶，$\|f\|_p$ 至多为常数乘 $P_{j,\pm}f$ 的平方函数范数。这里的反向界没有声称每个单独频带能从其他频带恢复。

## 31.2 端点可各不相同的区间投影

令 $Q_{(a,b)}$ 为符号 $1_{(a,b)}$ 的 Fourier 乘子，$P_+$ 为正半轴投影。复调制 $M_t f(x)=e^{itx}f(x)$ 把频率往右移动 $t$。因此
$$
 Q_{(a,b)}=M_a P_+ M_{-a}-M_b P_+M_{-b},
 \qquad P_+=\tfrac12(I+iH)
$$
在 $L^2$ 上成立，端点值忽略不计。第九章的 Hilbert 乘子是 $-i\operatorname{sgn}(\xi)$，故右式确为正半轴投影；由上一章的乘子定理，它有有界的 $L^p$ 延拓。

**引理 31.2（不同区间的一次平方和估计）。** 对任意有限列区间 $(a_j,b_j)$ 与 $v_j\in L^p$，有
$$
 \left\|\left(\sum_j|Q_{(a_j,b_j)}v_j|^2\right)^{1/2}\right\|_p
 \le C_p
 \left\|\left(\sum_j|v_j|^2\right)^{1/2}\right\|_p .
$$

**证明。** 先把同一个 $P_+$ 分别作用于 $v_j$。随机符号可以因线性移到算子内部，应用 $P_+$ 的单个 $L^p$ 界，再用首节的随机矩不等式两次，便得到其逐分量作用的 $L^p(\ell^2)$ 界。若第 $j$ 个分量各自有调制 $M_{a_j}$，调制仍逐点保持分量的模，因此整个平方和的范数不变。对区间公式的两项分别取此界，再用 $L^p(\ell^2)$ 的三角不等式，得到与端点、项数无关的估计。

## 31.3 一个二进带内只控制总变差，就已足够

对有界可测 $m$，记
$$
 V=\sup_{j\in\mathbb Z}
 \max\{\operatorname{Var}_{(2^j,\,2^{j+1})}(m),
        \operatorname{Var}_{(-2^{j+1},\,-2^j)}(m)\},
$$
每段的变差按几乎处处代表的有界变差定义。复值情形可用分布导数的总变差，亦即取右连续代表后所有分割上的差的模之和的上确界。各带的交界点可以有跳跃。

**定理 31.3（实轴 Marcinkiewicz 乘子判据）。** 若 $\|m\|_\infty+V<\infty$，则对 $1<p<\infty$，
$$
 \|T_m\|_{p\to p}\le C_p(\|m\|_\infty+V).
$$
历史上的环带变差思想可见 [Marcinkiewicz 的 Fourier 级数乘子论文](https://www.impan.pl/en/publishing-house/journals-and-series/studia-mathematica/all/8/1/93483/sur-les-multiplicateurs-des-series-de-fourier)；下面证明的是实轴形式。

**证明。** 对固定有限指标族，用 $J_j=(a_j,b_j)$ 表示包含相应 $P_{j,\pm}$ 支集内部的放大环带，可取正侧 $(2^{j-1},2^{j+1})$ 和反射得到的负侧；支集至多在端点接触，不影响乘子。$J_j$ 每个最多跨相邻两段变差带，加上一处跳跃。$m$ 在 $J_j$ 内的分布导数 $\nu_j$ 是复有限测度，其总变差至多 $2V+2\|m\|_\infty$，因为交界两侧的单侧极限相差至多 $2\|m\|_\infty$。令 $c_j$ 为从 $J_j$ 内趋向左端的极限，就有
$$
 m(\xi)1_{J_j}(\xi)=c_j 1_{J_j}(\xi)+\int_{J_j}1_{(s,b_j)}(\xi)\,d\nu_j(s)
 \quad\text{对几乎处处的 }\xi .
$$
这是有界变差函数的积分表示；在个别跳点，选是否包含端点不影响后续算子。

给每个 $j$ 独立选 $s_j$，其分布为 $|\nu_j|/|\nu_j|(J_j)$（零测度项略去）。在 $L^p(\ell^2)$ 中计算这组选择的共同平均，而不是分量逐个估计再相加。具体地，第 $j$ 项的积分算子等于下列分量的乘积概率平均：
$$
 |\nu_j|(J_j)\omega_j(s_j) Q_{(s_j,b_j)}v_j,\qquad
 d\nu_j=\omega_j\,d|\nu_j|,\qquad |\omega_j|=1 .
$$
对每个端点组，$L^p(\ell^2)$ 范数不超过 $C_p(2V+2\|m\|_\infty)\|(v_j)\|_{L^p(\ell^2)}$，由引理 31.2 得到。再用积分的三角不等式，给平均同一个界。端点依赖的强可测性由调制在 $L^p$ 中强连续得到；也可先对有限测度的简单平均求界，再取极限。最初在 $L^p\cap L^2$ 核对积分表示，那里每个区间投影的符号明确。常数项 $c_jQ_{J_j}$ 也由引理 31.2 控制。于是对频率在相应 $J_j$ 的 $v_j$，得到统一向量界
$$
 \|(T_m v_j)_j\|_{L^p(\ell^2)}
 \le C_p(\|m\|_\infty+V)\|(v_j)_j\|_{L^p(\ell^2)}.
$$

最后取 $v_j=P_{j,\pm}f$。对 Schwartz $f,g$，在 Fourier 配对中插入配套频带，得到
$$
 \langle T_m f,g\rangle
 =\sum_{j,\pm}\langle T_m P_{j,\pm}f,\widetilde P_{j,\pm}g\rangle .
$$
对有限部分先用向量界，再由逐点 $\ell^2$ Cauchy–Schwarz 和命题 31.1 在 $p,p'$ 两侧分别求界，得到 $C_p(\|m\|_\infty+V)\|f\|_p\|g\|_{p'}$。有限部分沿全部频率带的极限给原来的 $L^2$ 配对，因为频率符号有界且分解在几乎处处收敛。于是 $T_m$ 在稠密测试函数上有 $L^p$ 延拓与同一估计。变差不用跨越整个频轴求和，它只在每段内部付一次代价，跨段的拼接由平方和估计处理。

## 31.4 多维频带怎样重新合成一个函数

在第31.1节，实线上的正、负半轴截片给出了分析端的平方函数。多维空间中可直接使用圆环截片。同一个平方估计还控制合成端，也就是把来自不同环带的一组函数加回去。合成时，每一项可以有自己的来源，只要它的频率留在指定环带内。

在 $\mathbb R^d$ 上用[第三十章](30_mikhlin_multipliers_and_annular_kernel_bounds.md)的 Fourier 约定与环带函数 $\eta=\chi-\chi(2\,\cdot)$。令 $P_j$ 的符号为 $\eta(2^{-j}\xi)$，其中 $j\in\mathbb Z$。固定 $0<a\le1/2$ 和 $2\le b<\infty$，取实值光滑函数 $\theta$，在 $a\le|\xi|\le b$ 上等于 $1$，支撑在 $a/2\le|\xi|\le2b$。记 $\widetilde P_j$ 为符号 $\theta(2^{-j}\xi)$ 的算子。这样 $\widetilde P_jP_j=P_j$，而且任何支撑在 $a2^j\le|\xi|\le b2^j$ 的 $L^2$ 频谱都被 $\widetilde P_j$ 保持。两类算子都是与可积核卷积，因而也在 $L^p$ 上定义。

**定理 31.4（多维光滑平方函数与环带合成）。** 设 $d\ge1$、$1<p<\infty$。对函数列 $v=(v_j)_{j\in\mathbb Z}$，写
$$
\|v\|_{L^p(\ell^2)}=\left\|\left(\sum_j |v_j|^2\right)^{1/2}\right\|_p .
$$
则分析算子 $A:L^p\to L^p(\ell^2)$、$Af=(P_jf)_j$ 有界。对 $\|v\|_{L^p(\ell^2)}<\infty$ 的函数列，合成算子
$$
Bv=\sum_j\widetilde P_j v_j
$$
在 $L^p$ 中收敛，沿任意穷尽 $\mathbb Z$ 的递增有限指标族所得极限相同，并有 $\|Bv\|_p\le C\|v\|_{L^p(\ell^2)}$。而且 $BAf=f$，故
$$
C^{-1}\|f\|_p\le \|(P_j f)_j\|_{L^p(\ell^2)}\le C\|f\|_p .
\tag{31.4}
$$
若每项都满足 $\widetilde P_j v_j=v_j$，则 $Bv=\sum_j v_j$。特别地，对任意有限组满足 $v_j\in L^p\cap L^2$、$\widehat v_j$ 在 $a2^j\le|\xi|\le b2^j$ 外几乎处处为零的函数，
$$
\left\|\sum_j v_j\right\|_p
\le C\left\|\left(\sum_j|v_j|^2\right)^{1/2}\right\|_p .
\tag{31.5}
$$
常数只依赖于 $d,p$ 和固定切片。

**证明。** 对有限指标集 $F$ 和任意符号 $\varepsilon_j=\pm1$，考虑符号和 $m_F(\xi)=\sum_{j\in F}\varepsilon_j\eta(2^{-j}\xi)$。每个 $\xi\ne0$ 只落在有界多个缩放环带中。由链式法则，在第 $j$ 项支撑上，
$$
|\xi|^{|\alpha|}\big|\partial^\alpha[\eta(2^{-j}\xi)]\big|
=|2^{-j}\xi|^{|\alpha|}\big|(\partial^\alpha\eta)(2^{-j}\xi)\big|
\le C_\alpha .
$$
因此 $m_F$ 的 Mikhlin 常数与 $F$、所选符号无关。由定理 30.1 先控制 $\|\sum_{j\in F}\varepsilon_j P_j f\|_p$，再取 $p$ 次幂、对独立符号平均。把第31.1节的 Khintchine 下界逐点用在 $P_j f(x)$ 上并积分，得到 $\|(P_j f)_{j\in F}\|_{L^p(\ell^2)}\le C\|f\|_p$。同一论证对 $\theta$ 成立，因为它的缩放支集也只有固定的有限重叠。对有限集递增取极限，由单调收敛得到全族的两个平方函数上界。

写 $p'=p/(p-1)$。对 $h\in L^{p'}$，实值符号给出配对等式 $\langle \widetilde P_j v_j,h\rangle=\langle v_j,\widetilde P_j h\rangle$，其中 $\langle u,h\rangle=\int u\overline h$。可先在 Schwartz 函数上用 Plancherel 验证，再由卷积有界性和稠密性推广。逐点用 $\ell^2$ Cauchy–Schwarz，再用 Hölder 和上一步对 $\theta$ 的平方函数界，便得
$$
\begin{aligned}
\left|\left\langle\sum_{j\in F}\widetilde P_jv_j,h\right\rangle\right|
&\le \|(v_j)_{j\in F}\|_{L^p(\ell^2)}
     \|(\widetilde P_jh)_{j\in F}\|_{L^{p'}(\ell^2)}\\
&\le C\|(v_j)_{j\in F}\|_{L^p(\ell^2)}\|h\|_{p'} .
\end{aligned}
$$
取对偶上确界就是有限合成界。如果 $v\in L^p(\ell^2)$，则 $\left(\sum_{|j|>M}|v_j|^2\right)^{1/2}$ 几乎处处趋零，并由完整平方函数支配。支配收敛给出其 $L^p$ 范数趋零。用有限合成界估计两组部分和的差，取差集上的系数 $+1$ 或 $-1$，即可知只要两组指标都包含 $[-M,M]\cap\mathbb Z$，差的范数就由该尾项控制。于是 $L^p$ 完备性给出 $Bv$ 及所述范数界。若各项保持恒等，便得到普通求和，频谱支撑条件保证了这种恒等，故 (31.5) 成立。

最后对 $f\in L^p\cap L^2$，由 $\widetilde P_jP_j=P_j$ 与 $\sum_j\eta(2^{-j}\xi)=1$ 对 $\xi\ne0$ 成立，有限部分和 $\sum_{|j|\le M}\widetilde P_jP_jf$ 由 Plancherel 与支配收敛在 $L^2$ 中趋于 $f$。同一部分和在 $L^p$ 中趋于 $BAf$，两种范数收敛均蕴含依测度收敛，所以两个极限几乎处处相等。由 $L^p\cap L^2$ 在 $L^p$ 中稠密及 $A,B$ 有界，$BA$ 在整个 $L^p$ 上是恒等算子。定理的双向估计随之成立，且 $B$ 限制在 $A(L^p)$ 上是 $A$ 的有界逆。

环带条件在 (31.5) 中起实质作用。若任意取 $M$ 份同一个非零函数 $v\in L^p$，普通和的范数为 $M\|v\|_p$，平方函数的范数仅为 $\sqrt M\|v\|_p$。对符合频谱条件的环带数据可以统一求和，这正是[第一百一十五章](115_fractional_dispersion_strichartz_derivative_loss.md)从环带色散界过渡到全频估计所用的步骤。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　区间两端没有长短特权。** 用调制与酉缩放将任意非空有界区间投影变成标准区间 $(0,1)$ 的投影。说明为何在 $L^p$ 上这些投影的范数完全相同，并求 $p=2$ 的精确值。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　每圈只取一个符号。** 在正半轴令 $m(\xi)=(-1)^j$ 对 $2^j<\xi<2^{j+1}$，在负半轴令其为零。求 $V$，并说明正半轴上的总变差为何无限大；据此判断 $T_m$ 是否有界。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　每一圈内挑一条很窄的带。** 对任意区间 $I_j\subset(2^j,2^{j+1})$ 和有界复数 $c_j$，证明 $m=\sum_j c_j1_{I_j}$ 的 $L^p$ 乘子界与这些窄带的长度、位置无关。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　变差条件不是必要的。** 对 $t\ne0$，求 $m_t(\xi)=e^{it\xi}$ 在 $(2^j,2^{j+1})$ 上的总变差。直接写出 $T_{m_t}f$，比较所得乘子范数和定理的条件。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　两道粗滤镜叠起来。** 若 $m,n$ 均满足定理条件，证明 $mn$ 也满足，并给出每个频率带上的变差界。说明从 $T_mT_n$ 出发所得的界与从新符号出发有什么区别。

</div>

<div data-mb-exercise="ch31-ex06">

**31.6　给每个光滑频带独立调节增益。** 在第31.4节的设定中，令 $(a_j)_{j\in\mathbb Z}$ 为有界复数列。证明 $\sum_j a_jP_jf$ 对 $f\in L^p$、$1<p<\infty$ 在 $L^p$ 中收敛，算子范数至多为 $C\sup_j|a_j|$。在 $p=2$ 时，证明算子范数恰好等于 $\sup_j|a_j|$，并说明为什么只计算符号在半径 $2^j$ 的球面上的值仍需再用连续性。

</div>

[本章习题解答](SOLUTIONS.md#第三十一章)
