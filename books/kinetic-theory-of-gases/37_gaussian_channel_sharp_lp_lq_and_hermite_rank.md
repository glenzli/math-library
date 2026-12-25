# 第三十七章　各向异性的 Gaussian 通道把函数送进多高阶的可积空间

上一章证明标量 OU 半群从 $L^p$ 到 $L^q$ 的尖锐超收缩门槛。若不同速度方向的线性系数不一样，或者一个方向与另一个方向混合，第三十五章表明相对熵的最坏收缩系数由矩阵的最大奇异值控制。本章证明同一奇异值也决定一般 Gaussian 通道的完整 $L^p$ 到 $L^q$ 有界性，用 Hermite 多项式进一步说明已消去低阶矩的扰动何以有更快的二阶范数收缩。

## 37.1　从条件期望定义密度函数的通道

沿用 (35.1)：$C$ 是实 $d\times d$ 矩阵，$\|C\|_{\rm op}\le1$，输入 $X$ 为标准 Gaussian 时设 $Y=CX+\sqrt{I-CC^{\mathsf T}}Z$，$Z$ 为独立标准 Gaussian，二者边际均为 $\gamma_d$。在这一平稳联合分布下，对 $f\in L^p(\gamma_d)$ 定义密度侧函数算子
$$
 T_C f(y)=\mathbb E[f(X)\mid Y=y].
 \tag{37.1}
$$
若 $f$ 非负且积分为一，此函数就是把该输入相对密度经通道传播得到的输出相对密度；对其他函数仍是线性算子。由联合 Gaussian 协方差，$X-C^{\mathsf T}Y$ 与 $Y$ 的交叉协方差为零，故它们独立（即使残差协方差奇异）；残差协方差为 $I-C^{\mathsf T}C$。因而
$$
 T_C f(y)=\int f(C^{\mathsf T}y+\sqrt{I-C^{\mathsf T}C}z)\,d\gamma_d(z).
 \tag{37.2}
$$
这是相对密度的作用，故矩阵的转置方向不可与在输入点计算输出函数期望的另一侧算子混淆。

条件 Jensen 给 $\|T_Cf\|_p\le\|f\|_p$，$1\le p<\infty$。由 (35.3) 的通道复合，先作用 $T_A$ 再作用 $T_B$ 等于 $T_{BA}$：该关系先对非负概率密度成立，再由线性性（分解正负部、实虚部及常数归一化）对任意 $L^p$ 函数成立。$T_{\rho I}$ 在 $0<\rho\le1$ 时恰是上一章时间 $-\log\rho$ 的 Mehler 算子；$\rho=0$ 时则取全局平均。

## 37.2　最大奇异值给出的精确有界性门槛

**定理 37.1（Gaussian 通道超收缩的完整条件）。** 设 $1<p\le q<\infty$，$r=\|C\|_{\rm op}\le1$。则
$$
 T_C:L^p(\gamma_d)\longrightarrow L^q(\gamma_d)
 \text{ 有界}\quad\Longleftrightarrow\quad
 (q-1)r^2\le p-1.
 \tag{37.3}
$$
有界时算子范数恰为一；否则范数比值的上确界为无穷。

**证明：充分性。** 若 $r=0$，输出函数恒为 $\int f\,d\gamma_d$，结论由 Hölder 不等式。若 $r>0$，分解 $C=(C/r)(rI)$ 且 $\|C/r\|_{\rm op}=1$，故 $T_C=T_{C/r}T_{rI}$。当 $r<1$，条件 (37.3) 恰为上一章定理36.2 对时间 $-\log r$ 的条件，所以 $\|T_{rI}f\|_q\le\|f\|_p$；再由 $T_{C/r}$ 在 $L^q$ 上收缩得目标结论。若 $r=1$，所列指数下 (37.3) 迫使 $p=q$，直接用 Jensen 即可。常数函数给算子范数一的下界。

**证明：必要性。** 对指数线性函数 $f_a(x)=e^{a\cdot x}$，用 (37.2) 和 Gaussian 矩母函数得
$$
 T_C f_a(y)=\exp\!\left((Ca)\cdot y+
                                   \frac{|a|^2-|Ca|^2}{2}\right).
$$
故
$$
 \frac{\|T_C f_a\|_q}{\|f_a\|_p}
   =\exp\!\left\{\frac{(q-1)|Ca|^2-(p-1)|a|^2}{2}\right\}.
 \tag{37.4}
$$
令 $a$ 沿 $C^{\mathsf T}C$ 的最大本征向量并不断放大模长。若 (37.3) 不成立，分式指数的二次系数严格为正，范数比无界。证毕。

这恢复了第三十五章的原则：不能因为一个非正规矩阵的本征值全为零，就认定一步转移已经把全部高阶矩恢复到 Gaussian 平衡。例如 $C=\begin{pmatrix}0&r\\0&0\end{pmatrix}$，$0<r<1$，其本征值全零，最大奇异值却为 $r$，故一步仍有有限的超收缩门槛；连续用同一通道两次，由 $C^2=0$，第二步后才成为全局平均。

对任意两次通道 $A,B$ 的复合，实际门槛应使用 $\|BA\|_{\rm op}$。利用 $\|BA\|_{\rm op}\le\|B\|_{\rm op}\|A\|_{\rm op}$ 可得充分条件，但它未必精确。例如上述非零幂零矩阵本身的范数为 $r$，乘积实际为零，而范数乘积为 $r^2>0$。

## 37.3　Hermite 阶数与不同方向的收缩

取概率论型 Hermite 多项式 $\mathrm H_k$，生成函数
$e^{tx-t^2/2}=\sum_{k\ge0}\mathrm H_k(x)t^k/k!$。多维正交基写为
$$
 h_{\boldsymbol m}(x)=\prod_{j=1}^d\frac{\mathrm H_{m_j}(x_j)}{\sqrt{m_j!}},
 \qquad \boldsymbol m=(m_1,\ldots,m_d)\in\mathbb N_0^d.
$$
一维 Hermite 多项式是标准 Gaussian 的完备正交系；由独立积测度的张量积，以上多维函数组成 $L^2(\gamma_d)$ 的完备正交归一基。记 $|\boldsymbol m|=\sum_jm_j$，称所有 $|\boldsymbol m|=k$ 的基向量张成的有限维空间为第 $k$ 阶 Hermite 子空间 $\mathcal H_k$。

**引理 37.2（通道保持 Hermite 阶数，并在每阶有精确范数）。** 在 $\mathcal H_k$ 上，算子 $T_C$ 的 $L^2$ 范数为 $r^k$（对 $k=0$ 约定 $r^0=1$，包括 $r=0$）。

**证明。** 对任意 $a$，由 (37.2) 的 Gaussian 矩母函数，
$$
 T_C(e^{a\cdot x-|a|^2/2})(y)
      =e^{(Ca)\cdot y-|Ca|^2/2}.
 \tag{37.5}
$$
在 $a=0$ 按齐次项比较，得到各阶 Hermite 子空间保持不变。逐阶比较可在 $L^2$ 进行：左侧输入的 Hermite 生成级数在 $L^2$ 中收敛，因其平方系数和为 $e^{|a|^2}$，对有界的 $a$ 取一致截断收敛，利用 $T_C$ 在 $L^2$ 的有界性即可将生成函数系数传过算子。具体对任意固定 $a$ 用标量参数 $t a$ 的一元生成级数比较，得到方向上的齐次项；再变化 $a$，这些多项式系数张成整个 $\mathcal H_k$。

将 $C$ 作奇异值分解 $C=U\Lambda V^{\mathsf T}$，$U,V$ 正交，$\Lambda=\operatorname{diag}(\sigma_1,\ldots,\sigma_d)$。正交变换的通道为 $T_U f(y)=f(U^{\mathsf T}y)$，由测度不变性在每阶上等距可逆。由复合关系，$T_C=T_U T_\Lambda T_{V^{\mathsf T}}$，故每阶的算子范数只需计算对角矩阵。将 (37.5) 沿各坐标展开得到
$$
 T_\Lambda h_{\boldsymbol m}
     =\left(\prod_{j=1}^d\sigma_j^{m_j}\right)h_{\boldsymbol m}.
$$
这里 $\sigma^0=1$（即便 $\sigma=0$）。对 $|\boldsymbol m|=k$，最大乘子为 $(\max_j\sigma_j)^k=r^k$：任一多指标的乘积不超过这个值，把全部 $k$ 阶放在最大奇异值的方向即可达到。证毕。

**推论 37.3（消去低阶后的二阶收缩）。** 若 $f\in L^2(\gamma_d)$ 且其所有低于整数 $m\ge1$ 的 Hermite 分量为零，则
$$
 \|T_C f\|_2\le r^m\|f\|_2,
 \tag{37.6}
$$
而该常数在这类函数中精确可达到。

**证明。** 展开 $f=\sum_{k\ge m}f_k$，$f_k\in\mathcal H_k$。由引理37.2 各阶仍互相正交，得
$\|T_Cf\|_2^2=\sum_{k\ge m}\|T_Cf_k\|_2^2\le\sum_{k\ge m}r^{2k}\|f_k\|_2^2\le r^{2m}\|f\|_2^2$。取纯第 $m$ 阶的最大奇异方向 Hermite 函数达到等号。如果 $r=0$，该类函数已具有零平均，转移恒为零，精确常数也为零。证毕。

例如 $m=1$ 表示零平均；$m=2$ 还要求同每个一次函数正交；$m=3$ 再消去各二次中心化多项式。这些是 $L^2$ 中的线性约束，不能直接等同于相对熵的统一非线性收缩常数变成 $r^{2m}$。

## 37.4　在高阶范数内利用低阶消去

可利用尖锐超收缩和 (37.6) 联合得到一个高阶范数的衰减界。如果 $2\le q<\infty$ 且 $r\sqrt{q-1}\le1$，设 $a=(q-1)^{-1/2}\in(0,1]$，分解 $C=(aI)(C/a)$。由此 $T_C=T_{aI}T_{C/a}$，先施加 $C/a$ 的二阶收缩，再应用 $aI$ 在 $L^2\to L^q$ 的临界超收缩（定理37.1）。

**推论 37.4（保持 Hermite 阶数的高阶范数估计）。** 在上述条件及低于 $m\ge1$ 阶分量均为零时，
$$
 \|T_C f\|_q\le \big(r\sqrt{q-1}\big)^m\|f\|_2 .
 \tag{37.7}
$$

**证明。** 因 $\|C/a\|_{\rm op}=r/a\le1$，由 (37.6)，$\|T_{C/a}f\|_2\le(r/a)^m\|f\|_2$。应用临界超收缩给 $\|T_{aI}g\|_q\le\|g\|_2$，取 $g=T_{C/a}f$ 得 (37.7)。证毕。

这个界对 $q=2$ 精确，对其他 $q$ 本章只保证上界，并没有证明能够普遍达到。对第三十五章的非对称漂移 $C=e^{-tB}$，若已经有 $\|C\|_{\rm op}\le K e^{-\lambda t}$ 的长时估计，则当 $K\sqrt{q-1}e^{-\lambda t}\le1$ 时，由 (37.7) 得高阶范数不超过 $K^m(q-1)^{m/2}e^{-m\lambda t}\|f\|_2$。它依赖 Hermite 低阶消去及 $L^2$ 初态；不能据此直接扩张到任意初态、短时或一般非 Gaussian 动力学。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 对 $C=\operatorname{diag}(1/2,1/3)$，求从 $L^2$ 出发能保持范数不增的最大 $q$。对 $q$ 超过该值，写出一族范数比无界的指数函数。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 对 $C=\begin{pmatrix}0&1/2\\0&0\end{pmatrix}$，求一次和两次转移的 $L^2\to L^q$ 门槛，说明为何只比较单步最大奇异值的乘积会丢失信息。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 对 $\Lambda=\operatorname{diag}(1/2,1/4)$，在第2阶 Hermite 子空间列出三个标准基向量对应的乘子，核对 (37.6) 对 $m=2$ 的精确常数。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 若输入 $f\in L^2(\gamma_d)$ 满足 $\int f\,d\gamma_d=0$、$\int x_if\,d\gamma_d=0$ 对所有 $i$，且 $r=1/4$，使用 (37.7) 求 $q=5$ 时的 $L^5$ 范数上界，并与二阶范数的精确界比较。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 对对角漂移 $B=\operatorname{diag}(1,3)$，令 $C_t=e^{-tB}$。求 $L^{3/2}$ 到 $L^5$ 的最短超收缩时间；若 $f$ 的低于第3阶 Hermite 分量为零，求在足够长时间内从其 $L^2$ 初态范数得到的 $L^5$ 上界及适用时间条件。

</div>
