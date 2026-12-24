# 第二十五章　鞅变换读到的权重代价，为什么恰好随 A₂ 线性增长

上一章把算子配对压成了少数二进区间上的两次平均。现在给函数加权时，真正难处理的是这两次平均一个自然对应权重，另一个却对应倒数权重。若直接把它们分别用两个普通极大函数控制，往往会多付不必要的常数。稀疏区间留下的不交部分让两种权在同一个集合内重新配对，可以把全部代价归到一个 $A_2$ 常数上。最后还要检查这是证明产生的损失，还是确有权和变换会把这一线性损失用满。

## 25.1 两套带权平均，在同一块剩余地上相遇

固定顶区间 $Q_0$。设 $w>0$ 几乎处处，$w,\sigma=w^{-1}$ 在 $Q_0$ 上可积，记
$$
 [w]_{A_2}=\sup_{I\in\mathscr D(Q_0)}
                       \frac{w(I)\sigma(I)}{|I|^2},
 \quad
 \langle F\rangle_{I,\nu}=\frac{1}{\nu(I)}\int_I F\,d\nu,
$$
其中 $w(I)=\int_Iw$，$\sigma(I)=\int_I\sigma$；带权平均的下标 $\nu$ 也用于这两种测度。$\nu$ 极大函数 $M_\nu F$ 只在当前二进格中取包含观测点的区间的 $\nu$ 平均绝对值，不是把平均的分母仍取 Lebesgue 长度。

**引理 25.1（相对测度的二进 $L^2$ 极大界）。** 若 $\nu$ 是顶区间上的有限正测度，各非空二进区间均有正质量，则 $\|M_\nu F\|_{L^2(\nu)}\le2\|F\|_{L^2(\nu)}$。

**证明。** 先只取有限层。每个超水平集 $\{M_\nu F>\ell\}$ 是极大的越阈区间的不交并，故
$$
       \ell\,\nu\{M_\nu F>\ell\}\le
              \int_{\{M_\nu F>\ell\}}|F|\,d\nu .
$$
将该式乘 $2$ 对 $\ell$ 积分，左侧给极大函数的二次范数，右侧用 Tonelli 得 $2\int |F|M_\nu F\,d\nu$。对有限层极大函数可直接使用 Cauchy–Schwarz，得到所需界。再令层数增加，由单调收敛保留同一常数。$\square$

**定理 25.2（稀疏形式与线性 $A_2$ 界）。** 若 $[w]_{A_2}<\infty$ 且 $\mathcal S$ 为 $\eta$-稀疏，则
$$
 \mathcal A_{\mathcal S}(f,g)
 \le \frac{4}{\eta}[w]_{A_2}\,
                \|f\|_{L^2(w)}\|g\|_{L^2(\sigma)} .
 \tag{25.1}
$$
因此任一有限二进鞅变换 $T_\epsilon f=\sum_I\epsilon_I\langle f,h_I\rangle h_I$、$|\epsilon_I|\le1$ 都满足
$$
                     \|T_\epsilon f\|_{L^2(w)}
                              \le 64[w]_{A_2}\,\|f\|_{L^2(w)} .
 \tag{25.2}
$$

**证明。** 令 $F=|f|/\sigma$、$G=|g|/w$，则
$$
 \langle |f|\rangle_I=\frac{\sigma(I)}{|I|}\langle F\rangle_{I,\sigma},
 \qquad
 \langle |g|\rangle_I=\frac{w(I)}{|I|}\langle G\rangle_{I,w}.
$$
所以 (24.2) 恰为
$$
 \sum_{I\in\mathcal S}
        \frac{w(I)\sigma(I)}{|I|^2}
        |I|\,\langle F\rangle_{I,\sigma}\langle G\rangle_{I,w}.
$$
对稀疏剩余集合 $E_I$，由 Cauchy–Schwarz 有 $|E_I|\le \sqrt{w(E_I)\sigma(E_I)}$。结合 $|I|\le |E_I|/\eta$，再在区间索引中作 Cauchy–Schwarz，稀疏形式不超过
$$
 \frac{[w]_{A_2}}{\eta}
  \left(\sum_I\langle F\rangle_{I,\sigma}^2\sigma(E_I)\right)^{1/2}
  \left(\sum_I\langle G\rangle_{I,w}^2w(E_I)\right)^{1/2}.
$$
在 $E_I$ 上，各平均不超过各自的 dyadic 极大函数。各 $E_I$ 不交，故两因子分别不超过 $\|M_\sigma F\|_{L^2(\sigma)}$ 和 $\|M_wG\|_{L^2(w)}$。用引理以及 $\|F\|_{L^2(\sigma)}=\|f\|_{L^2(w)}$、$\|G\|_{L^2(w)}=\|g\|_{L^2(\sigma)}$，得到 (25.1)。对鞅变换，由 $L^2(w)$ 与 $L^2(\sigma)$ 在无权积分配对下的对偶，结合上章 $8$ 倍的 $1/2$-稀疏支配，结果就是 (25.2)。$\square$

## 25.2 一条交替符号链把线性阶用满

**命题 25.3（线性幂次不能普遍降低）。** 在 $Q_0=(0,1)$ 的二进格上，存在权 $w$ 和一系列有限支持乘子，使 $[w]_{A_2}$ 可任意大，而变换范数至少是它的一个固定正常数倍。

**证明。** 取 $0<\beta\le1/2$，$\alpha=1-\beta$，$w(x)=x^\alpha$、$\sigma(x)=x^{-\alpha}$。对从零开始的区间 $(0,r)$，两平均乘积为 $1/((1+\alpha)(1-\alpha))$；对其他 dyadic 区间，最大横坐标至多是最小横坐标的两倍，故两平均乘积至多 $2^\alpha$。于是 $[w]_{A_2}$ 与 $\beta^{-1}$ 可比。

令 $I_k=(0,2^{-k})$、$J_m=I_m\setminus I_{m+1}$，只在 $I_0,\ldots,I_N$ 上取乘子 $(-1)^k$。以 $f(x)=x^{-\alpha}$ 测试；其 $L^2(w)$ 平方范数为 $1/\beta$。写 $q=2^\alpha$、$D=(q-1)/\beta$。通过两个半区间上的幂函数积分，
$$
             \langle f,h_{I_k}\rangle=D\,2^{k(1/2-\beta)} .
$$
在环 $J_m$ 上，$m\le N$，小于 $m$ 的层都在 Haar 正半面，第 $m$ 层在负半面，更深的层不相交，因此
$$
 (T_\epsilon f)|_{J_m}
       =D\left(\sum_{k=0}^{m-1}(-q)^k-(-q)^m\right)
       =D\left(\frac1{1+q}-\frac{q+2}{q+1}(-q)^m\right).
$$
其绝对值至少为 $Dq^m$，因为 $q^m\ge1$。而 $J_m$ 上 $f(x)\le q^{m+1}$，所以在这些环的并上 $|T_\epsilon f|\ge (D/q)|f|$。令 $N+1\ge\beta^{-1}$，则被遗漏的 $(0,2^{-N-1})$ 在 $\int |f|^2 w$ 中的质量比例为 $2^{-(N+1)\beta}\le1/2$。从而
$$
          \frac{\|T_\epsilon f\|_{L^2(w)}}{\|f\|_{L^2(w)}}
                              \ge \frac{D}{q\sqrt2}.
$$
$q$ 在 $\sqrt2$ 与 $2$ 之间，所以该量下界为绝对常数乘 $\beta^{-1}$，与 $[w]_{A_2}$ 同阶。$\square$

只测单个 Haar 方向可以检验 $A_2$ 条件是否有限，但得到的量是它的平方根；上面的交替链让许多尺度在同一批近零点上叠出更大的代价，才验证了线性阶的必要性。历史来源可参看 [Wittwer 关于鞅变换锐阶估计的论文](https://www.intlpress.com/site/pub/files/_fulltext/journals/mrl/2000/0007/0001/MRL-2000-0007-0001-a001.pdf)。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1** 对单区间算子 $P_If=\langle f,h_I\rangle h_I$，证明其 $L^2(w)\to L^2(w)$ 范数恰为 $\sqrt{w(I)\sigma(I)}/|I|$，并给出使范数达到的输入。当所有单区间算子的范数一致有界时，能推出什么？

</div>

<div data-mb-exercise="ch25-ex02">

**25.2** 把引理 25.1 改成任意 $1<p<\infty$，证明 $\|M_\nu F\|_{L^p(\nu)}\le p/(p-1)\|F\|_{L^p(\nu)}$。积分层估计时写清乘的因子。

</div>

<div data-mb-exercise="ch25-ex03">

**25.3** 在 $(0,1)$ 的二进格中求幂权 $w(x)=x^\gamma$ 满足 $A_2$ 的指数范围；给出左端区间的精确乘积与非左端区间的统一上界。允许 $\gamma$ 为负。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4** 在命题 25.3 的例子中，若改为所有链上乘子均为 $+1$，求每个环 $J_m$ 上的变换值。指出交替符号对增长的关键影响；不要将“同号都取”误认为更坏的取法。

</div>

<div data-mb-exercise="ch25-ex05">

**25.5** 给每个二进区间指定 $|\epsilon_I|\le1$，并令 $T_N$ 为截断到前 $N$ 层的变换。证明当 $[w]_{A_2}<\infty$ 时，它们在任意 $f\in L^2(w)$ 上在加权范数中收敛，极限仍满足 (25.2)。可以先对有限 Haar 展开的函数做，再证明这些函数在 $L^2(w)$ 下稠密。

</div>

[本章习题解答](SOLUTIONS.md#第二十五章)
