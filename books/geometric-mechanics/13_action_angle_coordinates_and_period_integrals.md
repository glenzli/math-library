# 第十三章　绕一圈积出来的作用量怎样拉直运动

上一章把紧致、正则的共同水平集写成环面。知道轨道在环面上，还不足以把原来的 Hamilton 方程化简：随便选的环面角可能与守恒量的坐标不配对。关键是把每条整圈流的生成向量场与辛形式缩并，再利用「走一圈恰好回原点」逼出一个闭一形式。它的原函数就是与这条角配对的作用量。对余切系统，同一个量还能从熟悉的积分 $\oint p\,dq$ 读出。

## 13.1　整圈流迫使周期一形式闭合

沿用第十二章的记号，在小球 $B$ 上选好截面 $s(b)$ 与周期基矩阵 $\Lambda(b)$，第 $j$ 列是 $\lambda_j(b)$。以
$$
(\theta,b)\longmapsto \Phi\bigl(\Lambda(b)\theta,s(b)\bigr),
\qquad \theta\in\mathbb R^n/\mathbb Z^n
$$
把 $N$ 写成环面束的局部乘积。映射在每张纤维上由定理 12.2 给出微分同胚，并保持 $b$；微分沿纤维可逆、在基底上是恒等，故整张乘积图也是微分同胚。$d\theta_j$ 指从覆盖空间的坐标微分降下来的全局一形式，并不是某个全局实值角函数的微分。

**定理 13.1。** 对每条周期基，基底上的一形式
$$
\alpha_j=\sum_{i=1}^n\Lambda_{ij}(b)\,db_i
$$
都是闭的，且这些一形式处处线性无关。缩小 $B$ 后可取局部基底坐标 $I_1,\ldots,I_n$ 满足 $dI_j=\alpha_j$。

**证明。** 增大 $\theta_j$ 的向量场是 $Y_j=\sum_i\Lambda_{ij}(F)X_{F_i}$，所以 $\iota_{Y_j}\omega=F^*\alpha_j$。记其流为 $\psi_j^t$；它保持 $F$，且 $\psi_j^1=\mathrm{id}$。Cartan 公式与流的拉回微分公式给出
$$
\frac{d}{dt}(\psi_j^t)^*\omega
=(\psi_j^t)^*d(F^*\alpha_j)
=F^*(d\alpha_j).
$$
在 $[0,1]$ 上积分，左边是零，故 $F^*d\alpha_j=0$。拉回到截面 $s$ 即得 $d\alpha_j=0$。这里并未先假定 $Y_j$ 保辛；保辛是从周期性推出的。

$B$ 是小球，闭一形式有原函数，例如沿从 $c$ 到 $b$ 的直线积分即可。矩阵 $\Lambda$ 可逆，所以 $dI_j$ 独立；由反函数定理，缩小 $B$ 后 $I$ 可作坐标。$\square$

## 13.2　调一下角的零点，就得到正则坐标

**定理 13.2。** 可以把各角的零点随 $I$ 平滑调整，得到周期为 $1$ 的角 $\theta'_j$，使
$$
\omega=\sum_{j=1}^n d\theta'_j\wedge dI_j.
$$
任意在每张纤维上为常数的光滑 Hamilton 函数 $H=H(I)$ 满足
$$
\dot I=0,\qquad \dot\theta'_j=\frac{\partial H}{\partial I_j}.
$$

**证明。** 先用尚未调整的角，取闭二形式 $\eta=\omega-\sum_j d\theta_j\wedge dI_j$。与任一 $Y_k=\partial_{\theta_k}$ 缩并时，两项都给 $dI_k$，故 $\iota_{Y_k}\eta=0$。于是 $\eta$ 没有含 $d\theta$ 的分量；由 Cartan 公式，$\mathcal L_{Y_k}\eta=0$，故余下系数不依赖角。于是 $\eta=F^*\beta$，其中 $\beta$ 是基底上的闭二形式，闭性可用截面拉回检验。

取基底的一形式 $\gamma$ 满足 $d\gamma=\beta$，把它写成 $\gamma=\sum_j g_j(I)dI_j$。令 $\theta'_j=\theta_j+g_j(I)\bmod\mathbb Z$，则
$$
\sum_j d\theta'_j\wedge dI_j
=\sum_j d\theta_j\wedge dI_j+\sum_j dg_j\wedge dI_j=\omega,
$$
其中基底量的拉回已省略。这个变换只是每张环面平移，因而仍是乘积坐标。把一般向量场 $\sum_j(a_j\partial_{\theta'_j}+b_j\partial_{I_j})$ 与右式缩并得到 $\sum_j(a_jdI_j-b_jd\theta'_j)$；令它等于 $dH$ 即得运动方程。$\square$

例如两个频率都非零时，一条轨道能否闭合，要看是否有同一个时间把两个角都增加整数圈；两频率相等并不是必要的，频率比有理就够了。这个判据在下面的练习里也适用于某个频率为零的情形。

## 13.3　作用量是周期轨道上的一形式积分

设一个一形式 $\vartheta$ 满足 $d\vartheta=-\omega$；在余切坐标中可用 $\vartheta=\sum_i p_i\,dq^i$。在乘积邻域 $N$ 中，定理 13.2 自身也给出一个这样的原始形式。记 $C_j(b)$ 为 $b$ 处第 $j$ 个角正向走一圈、其余角固定的有向闭曲线。

**定理 13.3。** $\oint_{C_j(b)}\vartheta=I_j(b)+k_j$，其中 $k_j$ 与 $b$ 无关，也不依赖该圈的起点。采用本章周期为 $1$ 的角时，右式不再除以 $2\pi$。

**证明。** 令 $\vartheta_0=\sum_k I_k\,d\theta'_k$，则 $d\vartheta_0=-\omega$，且在 $C_j(b)$ 上积分恰得 $I_j(b)$。差 $\vartheta-\vartheta_0$ 为闭一形式。沿基底的一条路径移动这一圈、或在同张环面中平移其起点，都会扫出一个圆柱，边界是终点的圈减起点的圈；由 Stokes 公式，闭一形式在这些圈上的积分相同。$\square$

**例 13.4。** 对 $H=(p^2+\nu^2q^2)/2$，$\nu>0$，正能量 $E$ 的轨道可参数化为 $q=\sqrt{2E}\cos u/\nu,\ p=-\sqrt{2E}\sin u$，且运动方向为 $u$ 增大。由
$$
\oint p\,dq=\frac{2E}{\nu}\int_0^{2\pi}\sin^2u\,du
=\frac{2\pi E}{\nu}
$$
得 $H=\nu I/(2\pi)$，即每单位时间转 $\nu/(2\pi)$ 圈。把角换成以弧度计的变量会改变作用量的归一化，但不能改变这条物理轨道。

这里构造的是正则环面附近的坐标，不需要假定一般系统的辛形式全局恰当，也不能拿它跨过频率、周期基失去光滑意义的奇异纤维。

## 13.4　习题

<div data-mb-exercise="ch13-ex01">

**1.** 对 $H=(p^2+\nu^2q^2)/2$，令 $\theta=u/(2\pi)\bmod 1$，$I=2\pi E/\nu$。直接在 $(\theta,I)$ 上计算 $dq\wedge dp$，核对悄悄交换一个楔积顺序会导致什么符号错误。

</div>

<div data-mb-exercise="ch13-ex02">

**2.** 令周期基变为 $\Lambda C$，其中 $C\in GL_n(\mathbb Z)$。给出一套对应的作用量与正则角，并证明角频率向量如何变化。用 $C=\begin{pmatrix}1&1\\0&1\end{pmatrix}$ 验证两个分量的公式。

</div>

<div data-mb-exercise="ch13-ex03">

**3.** 在二维环面乘积上取 $H(I)=I_1^2/2+I_2$。求闭轨道恰好出现在哪些 $I_1$，并求 $I_1=a/b$ 为既约分数且 $b>0$ 时的最小正周期。单独核对 $I_1=0$。

</div>

<div data-mb-exercise="ch13-ex04">

**4.** 若模型的辛形式是 $d\theta_1\wedge dI_1+d\theta_2\wedge dI_2+\kappa\,dI_1\wedge dI_2$，用只调整第二个角零点的方法得到正则形式，并说明为什么不是把 $\theta_2$ 减去同样的修正。

</div>

<div data-mb-exercise="ch13-ex05">

**5.** 若 $\vartheta'$ 和 $\vartheta$ 满足 $d\vartheta'=d\vartheta=-\omega$，不使用定理 13.3 的结论，直接证明二者的周期积分差与 $b$ 无关。证明在乘积邻域里能用适当的闭一形式任意改变这 $n$ 个常数而不改变运动频率。

</div>

[查看本章题解](SOLUTIONS.md#第十三章)
