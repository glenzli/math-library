# 第四十章　等周亏损小，凸体离一个圆到底能够有多近

第三十八章通过支撑函数的 Fourier 展开证明平面光滑严格凸体的 Wulff 等周不等式。对于普通 Euclidean 等周不等式，还可以更精确地回答一个几何问题：周长给定后，若面积只比圆少一点，那么凸体在 Hausdorff 距离下离适当位置的圆盘有多远？本章不再只说明等号的形状，而直接从各个高次谐波的加权平方和构造显式距离上界，并证明这一上界的常数在选定的中心及同周长圆盘条件下不能普遍降低。

## 40.1　支撑函数与 Hausdorff 距离

对非空平面紧凸集 $K$，其支撑函数定义为
$$
 h_K(\theta)=\max_{x\in K}x\cdot n(\theta),\qquad
 n(\theta)=(\cos\theta,\sin\theta).
$$
记单位闭圆盘为 $B_1$。支撑函数唯一决定紧凸集：$K$ 为所有支撑半平面的交，这可以由点到闭凸集的最近点分离直接证明。Minkowski 和满足 $h_{K+L}=h_K+h_L$，且 $h_{K+x}=h_K+x\cdot n$。

**命题 40.1（支撑函数的距离恒等式）。** 两个非空紧凸集 $K,L$ 的 Hausdorff 距离满足
$$
 d_H(K,L)=\max_{\theta}|h_K(\theta)-h_L(\theta)|.
 \tag{40.1}
$$

**证明。** 按 Hausdorff 距离的定义，$d_H(K,L)$ 是最小的 $\delta\ge0$，使 $K\subseteq L+\delta B_1$ 且 $L\subseteq K+\delta B_1$。由支撑函数的唯一半平面描述，$A\subseteq B$ 当且仅当 $h_A\le h_B$ 对所有方向成立。又 $h_{L+\delta B_1}=h_L+\delta$。因此两包含条件等价于 $|h_K-h_L|\le\delta$ 在所有方向成立，求最小 $\delta$ 即得 (40.1)。证毕。

特别地，半径为 $r$、圆心 $c$ 的圆盘的支撑函数为 $r+c\cdot n$。故研究一个凸体离该圆盘的距离等价于研究支撑函数离常数加一次谐波的统一范数。

## 40.2　同周长圆盘的面积差，正是高次谐波的加权平方和

在本章后续，取支撑函数 $h=h_K\in C^2(\mathbb R/2\pi\mathbb Z)$、曲率半径 $h+h''>0$ 的光滑严格凸体。写 Fourier 展开
$$
 h(\theta)=r+\sum_{j\ge1}(a_j\cos(j\theta)+b_j\sin(j\theta)),
 \quad
 r=\frac1{2\pi}\int_0^{2\pi}h(\theta)d\theta .
 \tag{40.2}
$$
沿用第三十六、三十八章支撑公式，普通周长为 $P(K)=\int(h+h'')d\theta=\int h\,d\theta=2\pi r>0$，面积为 $A(K)=\frac12\int(h^2-(h')^2)d\theta$。因此由 Parseval，
$$
 A(K)=\pi r^2-\frac\pi2\sum_{j\ge2}(j^2-1)(a_j^2+b_j^2).
 \tag{40.3}
$$
一次谐波不贡献面积，是因为平移不改变几何量。定义中心向量 $c=(a_1,b_1)$，平移 $K$ 至 $K-c$ 后支撑函数只剩常数项与高次谐波。该中心选择恰消去一次谐波，在本章始终使用此中心；不需要预先假设它也是在所有圆心中最小化 Hausdorff 误差的中心。

记同周长圆盘 $L=c+rB_1$，面积节省（等周面积亏损）为 $D=\pi r^2-A(K)\ge0$，则 (40.3) 等价于
$$
 \sum_{j\ge2}(j^2-1)(a_j^2+b_j^2)=\frac{2D}{\pi}.
 \tag{40.4}
$$
普通等周亏损 $P(K)^2-4\pi A(K)$ 与此相差因子 $4\pi$。

## 40.3　由面积亏损推出 Hausdorff 稳定界

**定理 40.2（同周长圆盘的尖锐稳定界）。** 对上述光滑严格凸体，取中心 $c=(a_1,b_1)$ 及半径 $r=P(K)/(2\pi)$ 的圆盘，有
$$
 d_H(K,c+r B_1)^2\le\frac{3}{2\pi}\,[\pi r^2-A(K)].
 \tag{40.5}
$$
亦即
$$
 d_H(K,c+rB_1)\le
    \sqrt{\frac{3}{8\pi^2}\,[P(K)^2-4\pi A(K)]}.
$$

**证明。** 记 $f(\theta)=h(\theta)-r-c\cdot n(\theta)$。由 (40.4) 及 Cauchy 不等式，
$$
 \begin{split}
 |f(\theta)|^2
 &\le\left[\sum_{j\ge2}(j^2-1)(a_j^2+b_j^2)\right]
      \left[\sum_{j\ge2}\frac{\cos^2(j\theta)+\sin^2(j\theta)}{j^2-1}\right]\\
 &=\frac{2D}{\pi}\sum_{j=2}^\infty\frac1{j^2-1}
 =\frac{2D}{\pi}\,\frac34 .
 \end{split}
$$
最后用 $1/(j^2-1)=\frac12(1/(j-1)-1/(j+1))$ 求望远镜级数。这个 Cauchy 界也保证级数的绝对一致收敛：将求和限制于尾部，两个收敛和的尾量趋零。因此该 Fourier 代表确实等于原连续函数（其系数相同）。用 (40.1) 取最大即得 (40.5)。证毕。

如果记 $\delta=\sqrt{3D/(2\pi)}$，则由支撑函数比较可进一步读出
$$
 c+(r-\delta)B_1\subseteq K\subseteq c+(r+\delta)B_1
      \quad\text{当 }\delta<r.
 \tag{40.6}
$$
这是可直接解释的几何夹逼：面积亏损非常小时，凸体被夹在围绕同一中心的两条较近的圆之间。上式没有要求点态曲率半径也接近常数；高频的微小高度偏差经过二次导数仍可带来明显曲率起伏。

## 40.4　常数为何不能普遍改善

也许严格凸性会使 (40.5) 中的 Cauchy 不等式存在额外余量。事实上，对上述固定圆心选择及同周长比较，系数在光滑严格凸体类内就是最优的。

**定理 40.3（系数锐性）。** 对每个 $r>0$，不存在比 $3/(2\pi)$ 更小的普遍常数可替代 (40.5) 中的系数，而在所有具有该周长的光滑严格凸体上保持同一圆心规则的结论成立。

**证明。** 取有限和
$$
 f_N(\theta)=\sum_{j=2}^N\frac{\cos(j\theta)}{j^2-1},\quad
 h_N(\theta)=r+\epsilon_N f_N(\theta),\qquad N\ge2 .
$$
则 $f_N+f_N''=-\sum_{j=2}^N\cos(j\theta)$，所以选择 $0<\epsilon_N<r/(N-1)$，例如 $\epsilon_N=r/(2N)$，保证 $h_N+h_N''>0$。由第三十六章的支撑函数判别，$h_N$ 确为光滑严格凸体的支撑函数。它没有一次谐波、角平均 $r$，故圆心规则给零、同周长圆盘为 $rB_1$。设 $S_N=\sum_{j=2}^N1/(j^2-1)$，由 $\cos(j\theta)\le1$ 在所有项同号达到的 $\theta=0$，并用绝对值三角不等式，得 $\|f_N\|_\infty=S_N$。由 (40.3)，$D_N=\pi\epsilon_N^2S_N/2$。故
$$
 \frac{d_H(K_N,rB_1)^2}{D_N}=\frac{2S_N}{\pi}
           \ \longrightarrow\ \frac{3}{2\pi}.
$$
任何更小的普遍常数会被这组严格凸的有限 Fourier 例子打破，证毕。

注意构造中的扰动幅值随 $N$ 缩小以维持凸性。常数最优是比例极限的结论，不要求某个非圆的单一光滑严格凸体在 (40.5) 中恰好达到等号。

**例题 40.4（高频曲率与低支撑误差）。** 取 $h_n=r+\frac{r}{2(n^2-1)}\cos(n\theta)$（$n\ge2$），则曲率半径 $h_n+h_n''=r-\frac r2\cos(n\theta)$ 在 $[r/2,3r/2]$ 内振荡，最大偏离 $r/2$ 始终不减。然而同周长圆盘的 Hausdorff 距离为 $r/[2(n^2-1)]\to0$，面积亏损为 $\pi r^2/[8(n^2-1)]\to0$。这是为什么 (40.5) 的几何稳定性不能未经改进假设就升级为曲率的统一稳定性。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 对 $h(\theta)=r+\epsilon\cos(2\theta)$，其中 $|\epsilon|<r/3$，验证严格凸，求周长、面积、选定中心及同周长圆盘的 Hausdorff 距离。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 给定 $P(K)=2\pi$、$A(K)=0.99\pi$，用 (40.5) 求同周长圆盘的 Hausdorff 距离上界，并给出 (40.6) 的内外半径。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 直接利用支撑函数的平移关系，证明将 $K$ 平移向量 $x$ 时中心 $c$ 同时增加 $x$，所以 (40.5) 的比较不依赖初始坐标原点。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 计算 $S_N=\sum_{j=2}^N1/(j^2-1)$ 的精确有限和，核对定理40.3 所用的极限。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 设去掉一次谐波之后的支撑函数只含次数 $j\ge m$ 的非恒定项，$m\ge2$。用定理40.2 的同样方法证明更精细的界
$d_H(K,c+rB_1)^2\le(1/\pi)(1/(m-1)+1/m)\,D$。

</div>
