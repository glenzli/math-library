# 第四十七章　怎样从样条细网格中提取正交细节：有限掩模与消失矩

上一章证明均匀样条闭空间随二进尺度嵌套，而且上下两个极限分别是 $L^2$ 与零空间。本章具体处理一个尺度间的正交差空间 $W_0=V_1\ominus V_0$。粗尺度由整移位生成，一个细节生成函数也能使自己的整移位稳定地生成 $W_0$。令人有用的一点是，尽管粗尺度 B 样条并不是正交基，我们仍能由有限 Gram 符号显式构造这样的紧支撑细节函数，并证明其消失矩的阶数。

## 47.1　两个频率分支中的正交性

沿用 $p\ge0$、阶数 $m=p+1$、$G=G_p$ 和上一章的粗到细掩模
$$
 H(\theta)=2^{-p-1/2}(1+e^{-i\theta})^m.
$$
细尺度 $V_1$ 中任意函数有唯一表示 $\sum_k b_k\phi_{1,k}$，且 $b\in\ell^2(\mathbb Z)$。记其周期 Fourier 级数为 $B(\theta)=\sum_kb_k e^{-ik\theta}$（在 $L^2$ 意义），范数由 Gram 权重给出。对于两个细尺度系数级数 $B,C$，内积为
$$
 \langle f_B,f_C\rangle=\frac1{2\pi}
  \int_{-\pi}^{\pi}G(\theta)B(\theta)\overline{C(\theta)}\,d\theta .
 \tag{47.1}
$$
该式从有限序列的范数公式通过复极化恒等式及稠密性得到。粗尺度函数在这一表示下对应 $H(\theta)A(2\theta)$，其中 $A$ 为任意周期 $L^2$ 函数。

设候选细节函数 $\psi=\sum_k d_k\phi_{1,k}$，掩模为 $D(\theta)=\sum_kd_k e^{-ik\theta}$。它的整移位 $\psi(\,\cdot-j)$ 在细尺度表现为系数移位 $2j$，所以这些移位的线性组合对应 $D(\theta)C(2\theta)$。将 (47.1) 中粗尺度与细节项的内积按相差 $\pi$ 的频率配对，得到相互正交的充分条件
$$
 G(\theta)H(\theta)\overline{D(\theta)}
 +G(\theta+\pi)H(\theta+\pi)\overline{D(\theta+\pi)}=0 .
 \tag{47.2}
$$
事实上其必要性也成立，如果两个空间中的任意粗、细系数函数所对应的线性组合都正交，则取任意一个函数恒一、另一个三角多项式，配对后得到 (47.2) 左端的全部 Fourier 系数零；若掩模为有限多项式，这个连续的 $\pi$ 周期函数遂恒零。我们下面直接构造满足 (47.2) 的有限掩模。

## 47.2　一个具体紧支撑细节掩模

**定理 47.1（紧支撑正交细节）。** 定义
$$
 D(\theta)=e^{-i\theta}\overline{H(\theta+\pi)}G(\theta+\pi).
 \tag{47.3}
$$
它具有有限 Laurent Fourier 展开，对应紧支撑细节函数 $\psi=\sum_k d_k\phi_{1,k}$；其所有整移位与粗尺度 $V_0$ 正交。并且这些整移位的闭线性空间恰为 $W_0$，它们构成其中的 Riesz 基。

**证明。** 首先 $G$ 是有限带宽三角多项式（第四十二章），$H$ 也是有限多项式，因而 (47.3) 有限 Fourier 展开，$\psi$ 为有限个紧支撑样条的和。代换 $\theta\mapsto\theta+\pi$ 后，
$$
 D(\theta+\pi)=-e^{-i\theta}\overline{H(\theta)}G(\theta).
$$
代入 (47.2)，两项恰相反，故正交。

为证明稳定性及完备性，将 $G(\theta)$、$G(\theta+\pi)$ 分别记为 $g_0,g_1$，并令
$$
 M(\theta)=
 \begin{pmatrix}
 H(\theta)&D(\theta)\\
 H(\theta+\pi)&D(\theta+\pi)
 \end{pmatrix}.
$$
它的两列在权内积 $\operatorname{diag}(g_0,g_1)$ 下正交。第一列的平方长度是 $2G(2\theta)$，由 (46.6)；第二列平方长度为
$$
 g_0|D(\theta)|^2+g_1|D(\theta+\pi)|^2
 =g_0g_1\bigl(g_0|H(\theta)|^2+g_1|H(\theta+\pi)|^2\bigr)
 =2g_0g_1G(2\theta).
 \tag{47.4}
$$
因 $A_p\le G\le1$，两长度都有严格正下界及有限上界。于是处处 $M$ 可逆，且 $M$ 和 $M^{-1}$ 均连续并在整个圆周上有界；这一点还可以从两列的正交、长度下界直接看出。

对于任意细尺度表示的周期 $L^2$ 系数函数 $B$，令
$$
 \binom{\alpha(\theta)}{\beta(\theta)}
 =M(\theta)^{-1}\binom{B(\theta)}{B(\theta+\pi)}.
 \tag{47.5}
$$
因矩阵逆统一有界，两系数函数皆平方可积。将 $\theta$ 平移 $\pi$ 时，矩阵与右侧都只交换两行，所以 $\alpha,\beta$ 是 $\pi$ 周期函数。故存在 $2\pi$ 周期平方可积函数 $A,C$，满足 $\alpha(\theta)=A(2\theta),\beta(\theta)=C(2\theta)$。由 (47.5) 第一行，
$$
 B(\theta)=H(\theta)A(2\theta)+D(\theta)C(2\theta).
$$
第一项是某个 $V_0$ 元素、第二项是细节移位的平方可和系数表示。后者的 Riesz 上下界由 (47.4) 及配对积分给出：对任意有限系数列 $c_k$，记 $C(\varphi)=\sum_k c_k e^{-ik\varphi}$，
$$
 \begin{aligned}
 \left\|\sum_k c_k\psi(\,\cdot-k)\right\|_2^2
 &=\frac1{2\pi}\int_{-\pi}^{\pi}
   |C(\varphi)|^2 G(\varphi/2)G(\varphi/2+\pi)G(\varphi)\,d\varphi,\\
 A_p^3\sum_k|c_k|^2
 &\le\left\|\sum_k c_k\psi(\,\cdot-k)\right\|_2^2
 \le\sum_k|c_k|^2 .
 \end{aligned}
 \tag{47.6}
$$
故该族的平方可和系数范围为闭空间。上一段分解说明这个闭空间与 $V_0$ 的正交直和恰是 $V_1$，从而它就是 $W_0$。证毕。

这里“正交细节”是指所有细节函数与较粗尺度 $V_0$ 正交；它们内部通常仅构成 Riesz 基，并不声称彼此正交归一。正交性层次的区分对后面的范数分解至关重要。

## 47.3　消失矩来自高阶的掩模零点

由 (46.5)，$H(\theta+\pi)$ 包含因子 $(1-e^{-i\theta})^m$，在零点处恰有 $m$ 阶零点。又 $G(\pi)>0$，故 (47.3) 中 $D$ 的零点重数同样为 $m$。细尺度的 Fourier 变换为
$$
 \widehat\psi(\xi)=2^{-1/2}\widehat B_p(\xi/2)D(\xi/2),
 \tag{47.7}
$$
其中 $\widehat B_p(0)=1$。因此 $\widehat\psi$ 在零点恰有 $m$ 阶零点。

**推论 47.2（消失矩及首个非零矩）。** 对 $r=0,1,\dots,m-1$，
$$
 \int_{\mathbb R}x^r\psi(x)\,dx=0,
 \tag{47.8}
$$
而 $r=m$ 的矩非零。

**证明。** $\psi$ 具有紧支撑且可积，所以 $\widehat\psi$ 的任意阶导数均可在积分内计算，$\widehat\psi^{(r)}(0)=(-i)^r\int x^r\psi(x)\,dx$。由上述准确零点重数，至 $m-1$ 阶导数为零，第 $m$ 阶不为零，得到所述结论。证毕。

这意味着细节函数对低于 $m$ 次的多项式变化不产生积分响应。更进一步，在其任意整数平移后也保持这些消失矩：$(y+k)^r$ 展开只含 $0,\dots,r$ 阶的幂，故每项积分仍为零。

## 47.4　跨尺度的分层正交分解

令 $W_j=V_{j+1}\ominus V_j$。尺度伸缩是 $L^2$ 等距映射，故 $W_j$ 由 $2^{j/2}\psi(2^j x-k)$ 的整移位式族稳定生成，Riesz 界与 (47.6) 相同。任意 $j<l$ 时，$W_j\subset V_{j+1}\subset V_l$，而 $W_l\perp V_l$，所以不同细节尺度相互正交。记 $P_j$ 为 $V_j$ 的正交投影，$Q_j$ 为 $W_j$ 的正交投影，则由嵌套性
$$
 Q_j=P_{j+1}-P_j .
 \tag{47.9}
$$
上一章 (46.7) 给 $P_jf\to f$ 当 $j\to+\infty$（稠密性及最佳逼近），也给 $P_jf\to0$ 当 $j\to-\infty$。因此
$$
 f=\sum_{j\in\mathbb Z}Q_j f,\qquad
 \|f\|_2^2=\sum_{j\in\mathbb Z}\|Q_jf\|_2^2 .
 \tag{47.10}
$$
证明时先在有限区间 $a\le j<b$ 求和 (47.9)，得到 $P_bf-P_af$，再令 $a\to-\infty,b\to+\infty$；内积正交给范数平方求和。由于每个尺度内部是 Riesz 基而非必然正交基，若要直接用细节移位系数计算每个 $\|Q_jf\|^2$，仍需要该层 Gram 公式 (47.6)，不能把所有系数平方无条件视作精确的能量和。

## 习题

<div data-mb-exercise="ch47-ex01">

**练习 47.1。** 在 $p=0$ 时计算 $H,D$，写出 $\psi$ 的时域表达式，核对其范数为一且积分为零。

</div>

<div data-mb-exercise="ch47-ex02">

**练习 47.2。** 由 (47.3) 直接验证相差 $\pi$ 的频率分支满足 (47.2)。

</div>

<div data-mb-exercise="ch47-ex03">

**练习 47.3。** 若 $p=1$，说明本章构造的 $\psi$ 哪些矩消失，并指出首个非零矩的阶数。

</div>

<div data-mb-exercise="ch47-ex04">

**练习 47.4。** 当 $G_p$ 的统一正下界为 $A_p$ 时，利用 (47.4) 推导整移位细节族的 Riesz 下界 $A_p^3$，并解释为什么不用再乘一个额外的二。

</div>

<div data-mb-exercise="ch47-ex05">

**练习 47.5。** 对任意 $f\in L^2$，证明 $\|P_af\|^2+\sum_{j=a}^{b-1}\|Q_jf\|^2=\|P_bf\|^2$（整数 $a<b$）。

</div>
