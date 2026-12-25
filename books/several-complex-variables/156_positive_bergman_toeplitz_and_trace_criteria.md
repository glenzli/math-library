# 第一百五十六章　正 Bergman Toeplitz 算子与迹类判据

前章研究正测度上的全纯函数平方积分，并用 Carleson 条件判定嵌入的有界性和紧性。将这个嵌入与其 Hilbert 伴随复合，就得到 Bergman 空间上的正 Toeplitz 算子。它具有清楚的再生核表示，也有一个尤其简单的迹类判据：把加权 Bergman 核的对角值在该正测度上积分即可。

## 156.1　由测度定义 Toeplitz 算子

沿用 $\mathbb B^n$ 上的 $A^2_\alpha$，记 $p=n+1+\alpha$，$K=K_\alpha$，$dV_\alpha=(1-|z|^2)^\alpha dV$。设 $\mu$ 是局部有限正 Borel 测度，并且满足第 155 章的 Carleson 条件。定义其嵌入 $J_\mu:A^2_\alpha\to L^2(\mu)$，则
$$
                              T_\mu=J_\mu^*J_\mu
\tag{156.1}
$$
是 Hilbert 空间上的有界自伴随非负算子，称为正测度的 Bergman Toeplitz 算子。取对第一变量线性的内积，有
$$
                         \langle T_\mu f,g\rangle_\alpha
                                  =\int_{\mathbb B^n}f\,\bar g\,d\mu .
\tag{156.2}
$$
反过来凡 (156.2) 给出有界算子，代 $g=f$ 即推出 $\mu$ 是 Carleson 测度。因此 (156.1) 的有界性恰由前章的测度小球条件控制，而且
$$
                           \|T_\mu\|=\|J_\mu\|^2
                               =\sup_{\|f\|_\alpha=1}\int|f|^2d\mu
$$
来自 Hilbert 空间的正算子范数公式。这些等式仅对正测度使用；若 $\mu$ 改为复测度或有符号测度，(156.1) 的正性与平方范数结构便一般不存在。

对 $a$ 处的核向量 $K(\cdot,a)$ 作测试，(156.2) 给
$$
                    T_\mu f(a)=\int_{\mathbb B^n}K(a,z)f(z)\,d\mu(z).
\tag{156.3}
$$
这个积分在给定 $a$ 时绝对收敛：用 $\mu$ 下的 Cauchy–Schwarz，因核向量和 $f$ 都属于 Bergman 空间，Carleson 条件保障各自 $\mu$-平方积分有限。若 $\mu=\varphi\,dV_\alpha$、$\varphi\ge0$ 有界，(156.3) 正是通常 Toeplitz 算子的形式 $T_\varphi f=P_\alpha(\varphi f)$，其中 $P_\alpha$ 为加权 Bergman 正交投影。这也说明正测度定义涵盖一些不能由有界密度给出的例子，例如点质量。

## 156.2　紧性与 Berezin 变换

设 $k_a=K(\cdot,a)/\sqrt{K(a,a)}$ 为归一化核向量。正 Toeplitz 算子的 Berezin 变换为
$$
                      \widetilde T_\mu(a)=\langle T_\mu k_a,k_a\rangle_\alpha
                                           =\int|k_a(z)|^2d\mu(z)=B_\mu(a).
\tag{156.4}
$$
它是非负的实函数，与第 155.4 节的核测试量完全一致。紧嵌入与紧 Toeplitz 算子等价：若 $J_\mu$ 紧，则有界算子复合 $J_\mu^*J_\mu$ 紧；反之若 $T_\mu$ 紧，对任意有界弱零序列 $f_j$，有
$$
                            \|J_\mu f_j\|^2
                                 =\langle T_\mu f_j,f_j\rangle
                                 \le\|T_\mu f_j\|\,\|f_j\|\to0,
$$
再由 Hilbert 空间的弱序列紧性推出 $J_\mu$ 紧。结合第 155 章，得到如下三者等价：$T_\mu$ 紧、小球质量比例 $\mu(D(a,r))/\delta(a)^p$ 在边界趋零、$\widetilde T_\mu(a)\to0$ 在边界成立。

这一结论如此简洁依赖于正测度和前章的 Carleson 判据，并不宣称一般 Bergman 有界算子的 Berezin 变换在边界趋零就蕴含紧性；对于一般算子，核向量只是一组特定的弱零向量，未必测试了全部。

## 156.3　正算子的迹与核对角积分

**定理 156.1。** 对满足 Carleson 条件的正测度 $\mu$，$T_\mu$ 为迹类当且仅当
$$
                            \int_{\mathbb B^n}K(z,z)\,d\mu(z)<\infty .
\tag{156.5}
$$
且在有限情形，$\operatorname{Tr}T_\mu$ 恰等于这个积分。

**证明。** 取 $A^2_\alpha$ 中的归一化单项式正交基 $\{e_j\}$。对正有界算子，在任一正交基下 $\sum_j\langle T_\mu e_j,e_j\rangle$ 的和（允许为无穷）给其广义正迹；其有限性是正有界算子为迹类的充要条件。这一标准 Hilbert 空间谱论结论可理解为 $T_\mu^{1/2}$ 的 Hilbert–Schmidt 范数平方等于该和。由 (156.2)，
$$
\begin{aligned}
          \operatorname{Tr}T_\mu
                &=\sum_j\int_{\mathbb B^n}|e_j(z)|^2d\mu(z)\\
                &=\int_{\mathbb B^n}\sum_j|e_j(z)|^2d\mu(z)
                 =\int_{\mathbb B^n}K(z,z)\,d\mu(z).
\end{aligned}
$$
第一步各项非负，第二步可用 Tonelli；最后再生核对角值由完整正交基展开得到。所以等式包括无穷的情形，有限性等价于迹类。证毕。

事实上 (156.5) 若成立，会自动保证 Carleson 有界性：点评价极值给 $|f(z)|^2\le K(z,z)\|f\|_\alpha^2$，积分即为 (155.1)。因而也可以先以 (156.5) 判定一个局部有限正测度给出迹类 Toeplitz，而无须预先单独验证 Carleson 条件。按照 (154.3)，该条件只与加权奇异质量
$$
                           \int_{\mathbb B^n}\delta(z)^{-p}\,d\mu(z)
$$
是否有限有关，二者相差固定常数 $c_\alpha$。它严格强于紧嵌入的一般要求，下一章将给径向权重的显式比较。

## 156.4　由归一化核求迹与有限原子例子

定义核框架测度 $d\tau(a)=K(a,a)dV_\alpha(a)$。对任意 $f\in A^2_\alpha$，再生性给
$$
                   \int|\langle f,k_a\rangle|^2d\tau(a)
                      =\int\frac{|f(a)|^2}{K(a,a)}K(a,a)dV_\alpha(a)
                      =\|f\|_\alpha^2 .
\tag{156.6}
$$
因此归一化核向量虽不是正交基，却提供连续的范数分解。对任意正有界算子 $T$，取 $T^{1/2}$ 的作用并用正交基 Parseval，
$$
\begin{aligned}
      \int\langle Tk_a,k_a\rangle d\tau(a)
       &=\int\sum_j|\langle T^{1/2}k_a,e_j\rangle|^2d\tau(a)\\
       &=\sum_j\int|\langle T^{1/2}e_j,k_a\rangle|^2d\tau(a)
        =\sum_j\|T^{1/2}e_j\|^2=\operatorname{Tr}T .
\end{aligned}
\tag{156.7}
$$
非负和再次允许 Tonelli；最后用 (156.6)。特别地
$$
                          \operatorname{Tr}T_\mu
                           =\int_{\mathbb B^n}\widetilde T_\mu(a)d\tau(a).
$$
这说明非负 Berezin 变换的积分也完整刻画了正算子的迹类性质，而非仅为一个上界。

若 $\mu=c\,\delta_b$ 为单个点质量，按 (156.3)
$$
                           T_\mu f=c f(b)K(\cdot,b).
$$
它的秩为一，唯一非零特征值为 $cK(b,b)$，正的单位特征向量为 $k_b$。多点正测度 $\mu=\sum_{j=1}^N c_j\delta_{b_j}$（各点互异、$c_j>0$）时，算子为相应秩一和，迹为 $\sum_jc_jK(b_j,b_j)$；其秩恰为 $N$。为证明精确秩，选复线性泛函 $\ell$ 使各 $\ell(b_j)$ 两两不同，这只需避开有限个真线性超平面。对这些不同的一元数值作 Lagrange 插值，就可构造多项式 $f_j$ 满足 $f_j(b_k)=\delta_{jk}$。于是点评价映射满到 $\mathbb C^N$，$J_\mu$ 的秩为 $N$。又 $\ker(J_\mu^*J_\mu)=\ker J_\mu$（由平方范数），故有限秩相等；这说明上述秩并非只是上界。

## 习题

<div data-mb-exercise="ch156-ex01">

**练习 156.1。** 从 (156.2) 直接证明 $T_\mu$ 正且自伴随，并证明它的有界性等价于测度的 Carleson 范数有限。

</div>

<div data-mb-exercise="ch156-ex02">

**练习 156.2。** 对 $T_\mu$ 证明 $\ker T_\mu=\ker J_\mu$，并用这一等式及有界序列的弱紧性证明 $T_\mu$ 紧等价于 $J_\mu$ 紧（其中关键范数估计要写出）。

</div>

<div data-mb-exercise="ch156-ex03">

**练习 156.3。** 取 $n=1,\alpha=0$，$\mu=c\,\delta_b$。写出唯一非零特征值、迹及 $\widetilde T_\mu(a)$ 的显式公式。

</div>

<div data-mb-exercise="ch156-ex04">

**练习 156.4。** 设 $\mu=dV_\beta$（$\beta>-1$）。用 (156.5) 给出 $T_\mu$ 为迹类的充要条件，并与第 155 章的有界、紧性条件比较。

</div>

<div data-mb-exercise="ch156-ex05">

**练习 156.5。** 在归一化核框架测度 $d\tau$ 上对恒等算子的 Berezin 变换积分，证明该积分无穷。再对秩一投影 $P_b:f\mapsto\langle f,k_b\rangle k_b$ 计算相应积分。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十六章)
