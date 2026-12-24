# 第二十九章　逐级放大地毯，哪一个缩放比例开始看见最拥挤的列

上一章可以自由挑两个尺度，于是总能在某个窗口里专门数最拥挤的列。如果事先规定小尺度永远等于大尺度的某个幂，窗口里就未必只需数行：缩得足够深时，又必须开放新的列。维数随这条规定变化的曲线，会显出两种计数办法在哪个位置交换。

**先修。** [局部后裔柱的三段计数](28_carpet_descendant_counts_and_local_dimensions.md)。

## 29.1　先给一个把序列尺度搬到欧氏图上的条件

假设允许的不同列号相差至少二；并且在每个允许列内，任意两个不同的行号也相差至少二。只要求**同一列中**的行号有空档，不需要所有行号跨列一起有空档。

设两条序列最后一次共享近正方形的级别是 $k$，所以序列距离为 $m^{-k}$。在级别 $k+1$ 第一次分开：若是第 $k+1$ 个列号分开，横坐标的当位差至少为 $2m^{-(k+1)}$，所有后续位能够抵消的量不超过 $m^{-(k+1)}$。若列号仍同，而新加入的行号分开，则该行号的位置是 $j=\ell(k+1)$，因为 $\ell$ 每级最多进一。这个位置的列相同，故竖向当位差至少 $2n^{-j}$，后续最多抵消 $n^{-j}$。又因为 $j\le\alpha(k+1)$，有 $n^{-j}\ge m^{-(k+1)}$。

两种情形都得欧氏距离至少 $m^{-(k+1)}$；上一组共同近正方形的直径又给上界 $\sqrt{1+n^2}\,m^{-k}$。所以编码 $\pi$ 是双 Lipschitz 同胚。这个分离条件是这里的**充分**条件，不是任意地毯的必要条件。

因此在该条件下，上一章的两个局部维数原样转移到欧氏 $K$。以下的二尺度谱也能转移：两个度量的球可互相用常倍半径夹住，所以大、小半径都只差常数倍；在序列中等价于两层级各变动有限次，下一节的计数只改变固定因子。

## 29.2　固定一个缩放规则

取 $0<\vartheta<1$，规定小球半径 $r=R^{1/\vartheta}$。只在这一类尺度对上求统一上界与统一下界所允许的指数，分别称上（Assouad）谱 $s_+(\vartheta)$ 和下谱 $s_-(\vartheta)$。下谱在本章的含义是要求对每个中心和所有足够小的 $R$ 都有 $c(R/r)^s$ 的覆盖数下界。

约到近正方形的尺度后，有

$$
l=k/\vartheta+O(1),\quad
a=\alpha k+O(1),\quad b=\alpha k/\vartheta+O(1).
$$

在 (28.1) 中，最大覆盖数由所有已固定的新行都选 $N_+$ 取得，最小覆盖数由都选 $N_-$ 取得。所以记 $\gamma=(b-k)_+$、$t=\min(k,b)-a$ 后，两个极值都是

$$
M^{l-k}(N/M)^{\gamma}N_\pm^{t}.
$$

取对数除以 $(l-k)\log m$ 即得谱。上下的 $O(1)$ 层误差只乘固定倍数，不会改变指数；因为所有极值窗口恰能实现，同一公式同时给出了上、下指数各自的锐性。

## 29.3　临界点在 $\vartheta=\alpha$

若 $\vartheta\ge\alpha$，$b\le k+O(1)$，所以新增列和行同时开放的段长 $\gamma=O(1)$。于是

$$
s_\pm(\vartheta)=\frac{\log M+\alpha\log N_\pm}{\log m}.
$$

若 $\vartheta<\alpha$，则

$$
\frac{\gamma}{l-k}\longrightarrow\frac{\alpha-\vartheta}{1-\vartheta},
\qquad
\frac{t}{l-k}\longrightarrow\frac{\vartheta(1-\alpha)}{1-\vartheta}.
$$

设 $s_{\rm B}=\bigl(\log M+\alpha\log(N/M)\bigr)/\log m$。综合两段公式，

$$
s_\pm(\vartheta)=
\begin{cases}
s_{\rm B}+\dfrac{\vartheta(1-\alpha)}{1-\vartheta}
\dfrac{\log(N_\pm/(N/M))}{\log m},&0<\vartheta<\alpha,\\[7pt]
\dfrac{\log M+\alpha\log N_\pm}{\log m},&\alpha\le\vartheta<1.
\end{cases} \tag{29.1}
$$

两式在临界点一致。上谱从盒维数向上走到最密列控制的平台，下谱从盒维数向下走到最疏列控制的平台。若所有列一样密，两种谱全程等于盒维数，转换仍然发生在前缀计数上，却不在最终指数里留下拐点。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** 在 $m=3,n=9$ 中取列 $0,2$，前者只留行 $0$，后者留行 $0,2,4,6$。核对分离条件，列出它的欧氏 Assouad 维数、下维数、盒维数与 Hausdorff 维数。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 对上一题的地毯，算 $\vartheta=1/4$ 时上谱、下谱。上谱或下谱是否已经到达平台？

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 为什么上一题换成 $\vartheta=3/4$ 后，两种谱直接等于相应的局部维数？从前缀计数解释，不仅代入公式。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 取 $m=2,n=4$、$D=\{(0,0),(1,0)\}$。给出两个不同序列编码到同一点的例子。为什么第 29.1 节不能用在这里？

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 从 (29.1) 直接核对谱在 $\vartheta=\alpha$ 连续、在 $\vartheta\downarrow0$ 时趋于盒维数，并指出什么条件下整条谱恒定。

</div>
