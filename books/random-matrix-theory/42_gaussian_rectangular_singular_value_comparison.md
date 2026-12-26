# 第四十二章　矩形高斯阵的极端奇异值：两次比较，各管一端

上一章用球面网检查所有方向，能判断样本数远大于列数时协方差接近单位阵；但若样本数与列数同阶，网点数带来的误差辨不清谱边的常数。矩阵的最大奇异值是两次最大化，最小奇异值却是先在输出方向最大化，再在输入方向最小化。两者需要的高斯比较并不一样：最大值看所有方向对的增量，最小最大值还必须区分同一行和不同行。

## 42.1　有限数组：为什么同一行的协方差要固定

**引理 42.1（有限高斯最小最大比较）。** 设 $I,J$ 是非空有限集，$X=(X_{ij})$ 与 $Y=(Y_{ij})$ 是两个中心实高斯数组。假定
$$
\begin{aligned}
\operatorname{Cov}(X_{ij},X_{ik})&=\operatorname{Cov}(Y_{ij},Y_{ik})
&& (i\in I,\ j,k\in J),\\
\operatorname{Cov}(X_{ij},X_{i'k})&\ge\operatorname{Cov}(Y_{ij},Y_{i'k})
&& (i\ne i',\ j,k\in J).
\end{aligned}
$$
则 $\mathbb E\min_i\max_j X_{ij}\ge\mathbb E\min_i\max_j Y_{ij}$；两数组自身的协方差允许奇异。

**证明。** 对实数组 $z=(z_{ij})$ 和 $\beta>0$，取
$$
f_i(z)=\beta^{-1}\log\sum_{j\in J}e^{\beta z_{ij}},
\qquad F(z)=-\beta^{-1}\log\sum_{i\in I}e^{-\beta f_i(z)}.
$$
$F$ 与 $\min_i\max_j z_{ij}$ 的误差绝对值不超过 $(\log |I|+\log |J|)/\beta$：先有 $\max_j z_{ij}\le f_i\le\max_j z_{ij}+(\log|J|)/\beta$，而 $F$ 在 $\min_i f_i$ 与 $\min_i f_i-(\log|I|)/\beta$ 之间。记 $p_{ij}=e^{\beta z_{ij}}/\sum_k e^{\beta z_{ik}}$、$q_i=e^{-\beta f_i}/\sum_l e^{-\beta f_l}$。链式求导给 $\partial_{ij}F=q_i p_{ij}$；对于 $i\ne i'$，由 $\partial q_i/\partial f_{i'}=\beta q_i q_{i'}$ 有
$$
\partial_{ij}\partial_{i'k}F=\beta q_iq_{i'}p_{ij}p_{i'k}\ge0.
\tag{42.1}
$$
在同一行内的二阶导数不需要同号，因为这组协方差的差已规定为零。

取 $X,Y$ 的独立实现，令 $Z_t=\sqrt t\,X+\sqrt{1-t}\,Y$。在 $0<t<1$ 时，对 $\mathbb EF(Z_t)$ 使用与引理 8.2 相同的高斯分部积分，得到
$$
\frac{d}{dt}\mathbb EF(Z_t)
=\frac12\sum_{i,i',j,k}
\bigl(\operatorname{Cov}(X_{ij},X_{i'k})-\operatorname{Cov}(Y_{ij},Y_{i'k})\bigr)
\,\mathbb E[\partial_{ij}\partial_{i'k}F(Z_t)]\ge0.
$$
梯度有界，二阶导数有界于只依赖 $\beta$ 的常数，故分部积分适用；可把奇异高斯写为独立标准坐标的线性像。端点由线性增长与支配收敛接上，最后让 $\beta\to\infty$ 消去一致误差。证毕。

## 42.2　比较双线性场和一对独立向量

设 $G$ 为 $m\times p$ 实矩阵，条目相互独立且标准高斯。记
$$
s_{\max}(G)=\max_{\|x\|=1}\|Gx\|,
\qquad
s_{\min}(G)=\min_{\|x\|=1}\|Gx\|,
\qquad
a_d=\mathbb E\|g_d\|,\quad g_d\sim\mathcal N(0,I_d).
$$
这里 $s_{\min}$ 是输入球面上的最小值，如果 $p>m$，则因为有非零核而恒为零；最小正奇异值稍后单记。在两个式子里都可把 $\|Gx\|$ 改写为 $\max_{\|y\|=1}\langle y,Gx\rangle$：当 $Gx=0$ 最大值为零，否则取 $y$ 与 $Gx$ 同方向。

**定理 42.2（矩形高斯阵的期望常数）。** 对正整数 $m,p$，
$$
\mathbb E s_{\max}(G)\le a_m+a_p,
\qquad
\mathbb E s_{\min}(G)\ge a_m-a_p.
\tag{42.2}
$$

**证明。** 对两组单位方向 $x,x'\in\mathbb R^p$、$y,y'\in\mathbb R^m$，设 $a=\langle x,x'\rangle$、$b=\langle y,y'\rangle$。双线性高斯族 $Z_{x,y}=\langle y,Gx\rangle$ 有协方差 $ab$，由独立条目逐项相乘即得。取 $W_{x,y}=\langle g_m,y\rangle+\langle h_p,x\rangle$，其中 $g_m,h_p$ 是独立标准向量，则 $W$ 的协方差为 $a+b$，坐标方差为二。$W$ 与 $Z$ 的增量方差相差
$$
2(2-a-b)-2(1-ab)=2(1-a)(1-b)\ge0.
$$
对有限组方向用引理 8.2 比较最大值；在整个球面上 $\max W=\|g_m\|+\|h_p\|$。

对最小最大值，把一枚独立标准正态 $\xi$ 加在 $Z$ 的所有坐标上。$X=Z+\xi$ 与 $W$ 坐标方差都为二，协方差差是 $1+ab-a-b=(1-a)(1-b)$；当输入方向相同，$a=1$，差为零；不同行的差非负。引理 42.1 适用于以 $x$ 为行、以 $y$ 为列的有限数组。加上的 $\xi$ 直接加在最小最大值上，取期望为零。而整个球面上 $\min_x\max_y W_{x,y}=\|g_m\|-\|h_p\|$。

两次比较都可从有限网过渡到球面。对固定的随机阵或向量，双线性或线性函数在两球面的积上一致连续；有限网的最大误差趋零，先求最大再求最小也不扩大一致误差。分别用 $\|G\|_F+|\xi|$ 与 $\|g_m\|+\|h_p\|$ 作可积控制，支配收敛给出 (42.2)。证毕。

对 $d\ge2$，极坐标给 $a_d=(d-1)\mathbb E(\|g_d\|^{-1})$：径向密度正比 $r^{d-1}e^{-r^2/2}$，将 $r^d e^{-r^2/2}$ 的积分分部一次即可。Cauchy–Schwarz 给 $a_d\mathbb E(\|g_d\|^{-1})\ge1$，且 $a_d\le\sqrt d$。加上 $d=1$ 的平凡下界，
$$
\sqrt{d-1}\le a_d\le\sqrt d\qquad(d\ge1).
\tag{42.3}
$$
因此 (42.2) 的首项常数确实是维数平方根的加减，而不是网的覆盖常数。

## 42.3　从期望到有置信度的谱区间

**推论 42.3（不随维数增大的奇异值误差）。** 对任意 $t>0$，
$$
\begin{aligned}
\mathbb P(s_{\max}(G)>a_m+a_p+t)&\le e^{-t^2/2},\\
\mathbb P(s_{\min}(G)<a_m-a_p-t)&\le e^{-t^2/2}.
\end{aligned}
\tag{42.4}
$$
若 $m,p$ 任意且 $d=\max(m,p)$、$q=\min(m,p)$，$G$ 的最小正奇异值 $s_{\min}^+(G)$ 几乎必然存在，且
$$
\mathbb P(s_{\min}^+(G)<a_d-a_q-t)\le e^{-t^2/2}.
\tag{42.5}
$$

**证明。** 对任意两个同形矩阵 $A,B$ 和单位向量 $x$，$|\|Ax\|-\|Bx\||\le\|(A-B)x\|\le\|A-B\|_F$。取最大值或最小值时，此统一误差界原样保留，故两函数关于标准高斯坐标都是 $1$-Lipschitz。应用第八章使用的高斯 Lipschitz 集中（对 $s_{\max}$ 取上尾，对 $-s_{\min}$ 取上尾），再代入 (42.2) 即得 (42.4)。标准高斯阵几乎必然秩为 $\min(m,p)$，可逐列条件于前面各列，利用真子空间的高斯概率为零。将较高的一侧作为行数，必要时取转置，转置保留所有正奇异值；此时没有输入零方向，(42.4) 第二式成为 (42.5)。证毕。

**例 42.4（高而窄的矩阵能保留长度）。** 若 $m\ge p$，在概率至少 $1-2e^{-t^2/2}$ 的事件上，
$$
\bigl[\sqrt{m-1}-\sqrt p-t\bigr]_+\,\|x\|
\le\|Gx\|\le(\sqrt m+\sqrt p+t)\|x\|
\quad(x\in\mathbb R^p).
$$
下界若为零只说明范数非负，不能证明远离奇异。下一章把这些排除异常谱点的上、下界，与整体谱在端点附近拥有正质量的事实合起来，得到样本相关阵的两个谱边。

## 习题

[查看本章题解](SOLUTIONS.md#第四十二章)

<div data-mb-exercise="ch42-ex01">

**练习 42.1（协方差的两条相等线）。** 在定理 42.2 中改用 $X_{x,y}=Z_{x,y}+\xi$。分别令 $x'=x$、$y'=y$、$x'=-x,y'=-y$，计算 $X,W$ 的协方差差。为什么不能只比较坐标方差就得到最小最大结论？

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2（单列数组验证比较方向）。** 令 $I=\{1,2\}$、$J=\{1\}$。令 $X_{11}=X_{21}$ 为同一个标准高斯，$Y_{11},Y_{21}$ 为两个独立标准高斯。检验引理 42.1 的条件，并精确算出两个期望最小值。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3（两行一列时的精确答案）。** 当 $m=2,p=1$，求唯一正奇异值的分布函数和期望。与 (42.2) 给出的区间比较；下尾界的阈值何时甚至不是正数？

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4（连续两个维数的 Gaussian 半径）。** 对 $d\ge2$，从极坐标积分推出 $a_d a_{d-1}=d-1$，再独立核对 (42.3) 的下界，并估计 $\sqrt d-a_d$。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5（从长度区间到协方差谱区间）。** 设 $m\ge p$、$\alpha\in(0,1)$，取 $t=\sqrt{2\log(2/\alpha)}$。用例 42.4 给出以至少 $1-\alpha$ 的概率包住 $G^\mathsf TG/m$ 全部特征值的区间，并给一个使下端严格为正的显式条件。

</div>
