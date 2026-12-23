# 第二十章　Wu 公式：从对角线读出切丛与自交奇偶

一个闭流形的切丛通常很难先拆成线丛再算特征类。但如果我们已经知道模二上同调的平方运算，就能把它们在最高次数的取值翻译成若干特定的上同调类。Wu 公式说，这些类再作一次总平方，恰好给出切丛的 Stiefel–Whitney 类。关键是同一条对角线的两种读法：它的法丛是切丛，它的上同调类又编码 Poincaré 配对。这个等式特别能解释四维流形上为什么二次类的自交奇偶受 $w_2$ 控制。

## 20.1　Wu 类表示一个取值泛函

设 $M$ 是闭连通光滑 $n$ 维流形，本章系数为 $\mathbb F_2$，不要求 $M$ 可定向。记 $\int_M$ 为顶次对模二基本类求值，并令其他次数的求值为零。由 Poincaré 对偶，对 $0\le i\le n$ 存在唯一 $v_i(M)\in H^i(M)$ 使得
$$
\int_M v_i(M)\,a=\int_M \mathrm{Sq}^i(a)\qquad
\text{对每个 }a\in H^{n-i}(M).
\tag{20.1}
$$
称 $v_i(M)$ 为第 $i$ 个 **Wu 类**，总类记 $v(M)=\sum_i v_i(M)$。因为 $\mathrm{Sq}^0$ 为恒等，$v_0=1$；当 $i>n-i$ 时，$\mathrm{Sq}^i$ 对 $H^{n-i}$ 为零，由非退化性得 $v_i=0$。特别地，$v(M)$ 自身在半维以上没有正次项。在式 (20.1) 所列的输入次数下，两边来自顶次类，连通性使同取值也等价于顶次类相等。这个结论不能推广为任意输入次数均有 $\mathrm{Sq}^i(a)=v_i a$。

把 $\int_M$ 应用于不一定齐次的类时，式 (20.1) 等价于 $\int_M\mathrm{Sq}(a)=\int_M v(M)a$。例如在 $\mathbb{RP}^n$ 上，取一次生成元 $x$，由于 $\int x^n=1$ 且 $\mathrm{Sq}^i(x^{n-i})=\binom{n-i}{i}x^n$，已经得到
$$
v_i(\mathbb{RP}^n)=\binom{n-i}{i}x^i .
\tag{20.2}
$$

## 20.2　对角线的两种读法

**定理 20.1（Wu 公式）。** $w(TM)=\mathrm{Sq}(v(M))$。等价地，第 $j$ 次分量为 $w_j(TM)=\sum_{p+q=j}\mathrm{Sq}^p(v_q(M))$。

**证明。** 令 $\Delta:M\hookrightarrow M\times M$ 为对角嵌入，$\delta=\Delta_!1$。它的法丛可识别为 $TM$：限制到对角线时环境的切丛是 $TM\oplus TM$，映射 $(u,v)\mapsto v-u$ 的核恰是切对角线，故商为 $TM$。用 (19.2) 得
$$
\mathrm{Sq}(\delta)=\Delta_!(w(TM)).
\tag{20.3}
$$

取由齐次类组成的基 $\{\alpha_\lambda\}$ 及其 Poincaré 对偶基 $\{\beta_\lambda\}$，归一为 $\int_M\alpha_\lambda\beta_\mu=\delta_{\lambda\mu}$。记 $a\boxtimes b=p_1^*a\,p_2^*b$，则
$$
\delta=\sum_\lambda\alpha_\lambda\boxtimes\beta_\lambda .
\tag{20.4}
$$
确实，取任意分解型类 $a\boxtimes b$，与右侧相乘后在 $M\times M$ 上求值，结果为 $\sum_\lambda(\int_M a\alpha_\lambda)(\int_M b\beta_\lambda)=\int_M ab$。这是 $a\boxtimes b$ 与左侧的配对值，由 (19.3) 可知。Künneth 同构保证这种测试遍历全部线性组合；Poincaré 配对非退化，所以得到 (20.4)。

现在沿第二因子取基本类读数，即令 $P(a\boxtimes b)=a\int_M b$，线性延拓到全部上同调。在 (20.3) 的右侧，(19.3) 验证 $P(\Delta_!c)=c$：对每个 $x$ 有
$$
\int_M P(\Delta_!c)\,x
=\int_{M\times M}\Delta_!c\,p_1^*x=\int_M cx.
$$
在左侧，(20.4) 与外积 Cartan 公式给
$$
\begin{aligned}
P\big(\mathrm{Sq}(\delta)\big)
&=\sum_\lambda \mathrm{Sq}(\alpha_\lambda)
          \int_M\mathrm{Sq}(\beta_\lambda)\\
&=\sum_\lambda \mathrm{Sq}(\alpha_\lambda)
          \int_M v(M)\beta_\lambda\\
&=\mathrm{Sq}\left(\sum_\lambda\alpha_\lambda
          \int_M v(M)\beta_\lambda\right)
=\mathrm{Sq}(v(M)).
\end{aligned}
$$
第二步用了 (20.1)，最后一步是把 $v(M)$ 展开到原基。这完成两种读法的比较。$\square$

[Milnor 与 Stasheff 的《Characteristic Classes》§11.6](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/milnor-stasheff2.pdf#page=141) 给出这一经典定理。这里处理的是切丛的 Wu 公式，不是在任意向量丛上单独把底空间的 Poincaré 泛函赋给该丛。

## 20.3　低次数：定向与四维交形式

由 $\mathrm{Sq}^1(1)=\mathrm{Sq}^2(1)=0$ 及 $\mathrm{Sq}^1(v_1)=v_1^2$，Wu 公式的前两阶是
$$
v_1=w_1(TM),\qquad v_2=w_2(TM)+w_1(TM)^2 .
\tag{20.5}
$$
如果 $M$ 是定向四维流形，$w_1(TM)=0$。对任意二次模二类 $a$，最高平方是杯平方，所以
$$
\int_M a^2=\int_M w_2(TM)\,a .
\tag{20.6}
$$
因此模二交配对 $(a,b)\mapsto\int_M ab$ 是交替的（每个 $a$ 的自配对为零），恰当且仅当 $w_2(TM)=0$；反向用的是完整的模二 Poincaré 对偶。若 $w_2=0$，对任意整二次类先模二化，便知其整自交数必为偶数。只知道整自由交形式是偶的时，不应反向使用 (20.6)，除非同时控制整数上同调约化到 $H^2(M;\mathbb F_2)$ 的像。

例如 $\mathbb{CP}^2$ 上二次生成元 $h$ 满足 $\int h^2=1$，所以 $w_2=h\ne0$。在 $S^2\times S^2$ 上，两份二次生成元 $a,b$ 各自平方为零；混合项在 $(a+b)^2$ 中出现两次也为零，所以 $w_2=0$。这种差异直接解释了两者的 Spin 提升结果（第十三章），不需事先写出切丛的线性分解。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 对 $\mathbb{RP}^4$，从 (20.1) 求所有 Wu 类，再由总平方求切丛的总 Stiefel–Whitney 类，并与稳定切丛公式复核。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 证明闭定向三维流形的所有正次切丛 Stiefel–Whitney 类都是零。说明这里何处用到维数三，何处用到可定向。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 在 $\mathbb{CP}^3$ 上从 (20.1) 求 $v$ 和 $w$。为什么虽然二次生成元自身的 $\mathrm{Sq}^2$ 非零，$v_2$ 却为零？

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 从 (20.1) 和 Cartan 公式证明 $v(M\times N)=v(M)\boxtimes v(N)$。用它计算 $\mathbb{RP}^2\times\mathbb{RP}^2$ 的 $v$ 以及切丛的 $w_2,w_4$。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 设 $f:M\to N$ 是两闭连通光滑 $n$ 维流形的同伦等价。证明 $f^*v_i(N)=v_i(M)$ 及 $f^*w_i(TN)=w_i(TM)$，并推出全部切丛 Stiefel–Whitney 数相同。证明中不能要求 $f$ 给出切丛的同构。

</div>
