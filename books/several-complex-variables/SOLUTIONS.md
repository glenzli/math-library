# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 记 $R_1=R$、$R_2=S$。在闭圆盘积上，每个坐标都满足 $|z_j|\le |a_j|+R_j$。这两个上界可以同时取到：若 $a_j\ne 0$，取 $z_j=a_j+R_j a_j/|a_j|$；若 $a_j=0$，取 $z_j=R_j$。因此 $|z|^2+|w|^2$ 在闭圆盘积上的最大值恰为 $(|a_1|+R)^2+(|a_2|+S)^2$。由于球 $B$ 由严格不等式定义，闭圆盘积包含在 $B$ 中恰好要求这个最大值小于 $1$。

若该最大值等于 $1$，开圆盘积仍包含在 $B$ 中。因为对其中每个点都有 $|z_j|\le |a_j|+|z_j-a_j|<|a_j|+R_j$，平方相加严格小于 $1$。上面达到最大值的点在闭圆盘积内而不在 $B$ 内。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 共轭和乘法都是连续映射，所以 $H$ 联合连续。又有 $H(z,0)=0$ 与 $H(0,w)=0$，两条坐标轴上的限制都是零函数。

固定 $w$ 后，$z\mapsto z\overline w$ 是复线性函数，因而全纯。固定 $z_0$ 后，若 $z_0=0$，切片为零；若 $z_0\ne 0$，则它在任意 $w_0$ 处的差商是
$$
\frac{H(z_0,w_0+h)-H(z_0,w_0)}{h}
=z_0\frac{\overline h}{h}.
$$
沿实数增量和纯虚数增量分别得到 $z_0$ 和 $-z_0$，所以这个切片处处不复可微。原点的任何开邻域都含有某个 $(z_0,0)$，其中 $z_0\ne 0$。该点的第二坐标切片已不满足定义 1.1，故只检查过原点的两条轴是不够的。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 若 $RS<1$，则闭圆盘积内有 $|zw|\le RS<1$，所以它包含在 $U$ 中。若 $RS\ge 1$，取 $z=R$、$w=1/R$，则 $|w|\le S$，但 $zw=1$。因此所求条件恰为 $RS<1$。

对 $|zw|<1$，有限几何和给出
$$
Q(z,w)=(1+w)\sum_{k=0}^N(zw)^k+\frac{(1+w)(zw)^{N+1}}{1-zw}.
$$
在满足 $RS<1$ 的闭圆盘积上，余项的模不超过
$$
\frac{(1+S)(RS)^{N+1}}{1-RS}.
$$
让 $N$ 趋于无穷，并把有限和中的每一项乘开，得到
$$
Q(z,w)=\sum_{k=0}^{\infty}z^kw^k+\sum_{k=0}^{\infty}z^kw^{k+1}.
$$
两串项的绝对值上界之和不超过 $(1+S)\sum_{k=0}^{\infty}(RS)^k$。因此它们可作为一份绝对且一致收敛的幂级数来求和。$z^p w^q$ 的系数在 $q=p$ 或 $q=p+1$ 时为 $1$，其余为零。由练习 1.4 的系数取回公式，这也是定理 1.6 给出的系数。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 记 $C_j(r_j)$ 为圆周 $|\zeta_j-a_j|=r_j$，按逆时针定向，$T_{\mathbf r}$ 为它们的乘积。设 $g_N$ 是 $g$ 的矩形部分和。由假设，$g_N$ 在 $T_{\mathbf r}$ 上一致趋于 $g$，故 $g$ 在这里连续，迭代积分按命题 1.5 证明中的参数化方法存在。用 $g_N$ 替换系数积分中的 $g$，所得误差的模至多为
$$
\sup_{\zeta\in T_{\mathbf r}}|g(\zeta)-g_N(\zeta)|
\prod_{j=1}^n r_j^{-\beta_j}.
$$
这个界来自各层圆周长和分母的模，且随 $N$ 增大趋于零。

对 $g_N$ 可逐项积分，因为它是有限和。单项式 $(\zeta-a)^\alpha$ 对应的归一化积分分解为 $n$ 个因子。第 $j$ 个因子用 $\zeta_j=a_j+r_je^{it}$ 参数化，得到
$$
\frac{1}{2\pi i}\int_{C_j(r_j)}
(\zeta_j-a_j)^{\alpha_j-\beta_j-1}\,\mathrm d\zeta_j
=\frac{r_j^{\alpha_j-\beta_j}}{2\pi}
\int_0^{2\pi}e^{i(\alpha_j-\beta_j)t}\,\mathrm dt.
$$
若 $\alpha_j=\beta_j$，该因子为 $1$；否则指数中的频率是非零整数，积分为零。因此乘积只在 $\alpha=\beta$ 时为 $1$，其余都为零。一旦 $N\ge\max_j\beta_j$，对 $g_N$ 的系数积分就等于 $b_\beta$。取极限便得到对 $g$ 的结论。

对于定理 1.6 的两组积分半径，取一组比两者都小的正半径。两个展开都在这个较小闭圆盘积上一致收敛到同一个 $f$。在同一组小圆周上使用刚证明的取系数公式，两套系数都等于同一个积分值，因而相同。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 以原点为中心，给每个坐标选同一个半径 $R>0$。相应的闭圆盘积包含在 $\mathbb C^n$ 中，故定理 1.6 适用。由练习 1.4，所得系数 $c_\alpha$ 与 $R$ 无关。在圆周积上 $\max_j|\zeta_j|=R$，所以式 (1.3) 给出
$$
|c_\alpha|\le C\,\frac{(1+R)^m}{R^{|\alpha|}}
\qquad (R>0).
$$
当 $|\alpha|>m$ 时，右端在 $R\to\infty$ 时趋于零，故 $c_\alpha=0$。

对于任意 $z\in\mathbb C^n$，取 $R>\max_j|z_j|$，再由定理 1.6 在该圆盘积上的展开可知
$$
f(z)=\sum_{|\alpha|\le m}c_\alpha z^\alpha.
$$
满足 $|\alpha|\le m$ 的多重指数只有有限个，所以这是整个 $\mathbb C^n$ 上的多项式；当 $m=0$ 时，它是常数。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 展开两个分量，得
$$
F(a+h)-F(a)=
\begin{pmatrix}
2a_1a_2h_1+a_1^2h_2\\
-h_1+2a_2h_2
\end{pmatrix}
+
\begin{pmatrix}
a_2h_1^2+2a_1h_1h_2+h_1^2h_2\\
h_2^2
\end{pmatrix}.
$$
当 $\|h\|\le1$ 时，$|h_1^2h_2|\le\|h\|^3\le\|h\|^2$；其余二次单项式的绝对值各不超过相应系数的绝对值乘以 $\|h\|^2$。因此可取
$$
C_a=1+|a_2|+2|a_1|.
$$
第一列向量式给出复线性近似，第二列向量式除以 $\|h\|$ 后趋于零。由定义 2.2，导数矩阵为
$$
DF(a)=\begin{pmatrix}
2a_1a_2 & a_1^2\\
-1 & 2a_2
\end{pmatrix}.
$$

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 对任意 $a=(a_1,a_2)$，
$$
Q(a+h)-Q(a)=\overline{a_2}h_1+a_1\overline{h_2}
+h_1\overline{h_2}.
$$
前两项构成实线性映射 $S$，末项的绝对值不超过 $\|h\|^2$。由定义 2.2，$Q$ 处处实可微，且 $D_{\mathbb R}Q(a)=S$。

若 $Q$ 在 $a$ 复可微，由命题 2.4，必须有 $S(ie_2)=iS(e_2)$。两边分别为 $-ia_1$ 和 $ia_1$，故 $a_1=0$。反之，若 $a_1=0$，$S(h)=\overline{a_2}h_1$ 本身就是复线性的，同一个余项估计给出复微分
$$
DQ(0,a_2)h=\overline{a_2}h_1.
$$
复可微点集 $\{(0,a_2):a_2\in\mathbb C\}$ 不含任何非空开集，因为任意小地改动第一坐标就能离开它。若 $Q$ 在某个非空开集全纯，命题 2.3 会使其中每一点都复可微，所以这是不可能的。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 记 $T(z_1,z_2)=(z_1+z_2,z_1z_2)$，则 $H=f\circ T$，且 $T(a)=w$。$T$ 在 $a$ 的一次增量是 $(h_1+h_2,\ a_2h_1+a_1h_2)$，第二分量剩下的项是 $h_1h_2$。由命题 2.3，
$$
DT(a)=\begin{pmatrix}1&1\\a_2&a_1\end{pmatrix}.
$$
同一命题保证 $f$ 在 $w$ 复可微。记 $A=f_{w_1}(w)$、$B=f_{w_2}(w)$，由命题 2.6，
$$
DH(a)=\begin{pmatrix}A&B\end{pmatrix}DT(a)
=\begin{pmatrix}A+a_2B&A+a_1B\end{pmatrix}.
$$
若 $a_1\ne a_2$，两列同为零时，相减得 $(a_1-a_2)B=0$，故 $B=0$，进而 $A=0$。反之 $A=B=0$ 足以使 $DH(a)=0$。若 $a_1=a_2=\lambda$，两列相同，充要条件是
$$
f_{w_1}(2\lambda,\lambda^2)+\lambda f_{w_2}(2\lambda,\lambda^2)=0.
$$
这个条件不要求两个偏导各自为零，例如取 $f(w_1,w_2)=w_2-\lambda w_1$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 写 $f=u+iv$。在 $W$ 上，$v\equiv0$。因 $W$ 是开集，在每个 $b\in W$ 处，沿任一实坐标方向作充分小的增量都还在 $W$ 内，所以 $v_{x_j}(b)=v_{y_j}(b)=0$。命题 2.3 给出 $f$ 在 $b$ 的复微分。应用命题 2.4，得到 $u_{x_j}(b)=u_{y_j}(b)=0$，从而 $Df(b)=0$。

取 $a\in W$ 和 $P(a,r)\subset W$。对任意 $z\in P(a,r)$，整条线段 $a+t(z-a)$（$0\le t\le1$）都在该圆盘积内。实值函数
$$
\phi(t)=f(a+t(z-a))
$$
在 $[0,1]$ 上连续，并在 $(0,1)$ 上可导：把沿线段的增量代入定义 2.2 的近似即可得到连续性和导数 $\phi'(t)=Df(a+t(z-a))(z-a)=0$。由实变量中值定理，$\phi(1)=\phi(0)$。所以 $f$ 在 $P(a,r)$ 上等于常数 $f(a)$。常数函数也全纯，故由定理 2.9，$f$ 在整个 $U$ 上等于 $f(a)$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 因 $U$ 开且含原点，取 $P(0,r)\subset U$。两列数从某项开始都在圆盘 $D_r=\{t\in\mathbb C:|t|<r\}$ 内。先固定一个满足 $v_k\in D_r$ 的 $k$，考虑 $z_1\mapsto f(z_1,v_k)$。在任一点 $(b,v_k)$ 的局部展开中把第二个增量取为零，就得到这个单变量函数在 $b$ 的局部幂级数；保留下来的项仍满足定义 2.1 的可和条件。它在充分靠后的每个 $u_j$ 处为零，零点在 $D_r$ 中聚于 $0$。圆盘连通，由引理 2.8，
$$
f(z_1,v_k)=0\qquad(z_1\in D_r).
$$

再固定任意 $z_1\in D_r$。函数 $z_2\mapsto f(z_1,z_2)$ 同样在 $D_r$ 上各点有局部幂级数，这次把第一个增量取为零即可。它在充分靠后的每个 $v_k$ 处为零，故由引理 2.8，它在 $D_r$ 上恒为零。这样就证明了 $f$ 在整个 $P(0,r)$ 上为零。最后对 $f$ 和零函数应用定理 2.9，得 $f\equiv0$ 于 $U$。

若只要求同下标的点为零，结论不成立。取 $U=\mathbb C^2$，$u_j=1/j$，$v_j=1/j^2$。例 2.10 的函数 $f(z_1,z_2)=z_2-z_1^2$ 在每个 $(u_j,v_j)$ 处都为零，却有 $f(0,1)=1$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 取 $0<\rho<2$、$1<\sigma<3$，在式 (3.1) 中令 $z=\rho e^{it}$、$w=\sigma e^{is}$。由于 $dz=iz\,dt$、$dw=iw\,ds$，得到
$$
c_{p,q}(f)=\frac{\rho^{-p}\sigma^{-q}}{(2\pi)^2}
\int_0^{2\pi}\int_0^{2\pi}
f(\rho e^{it},\sigma e^{is})e^{-i(pt+qs)}\,ds\,dt.
$$
若被积函数中的 $f$ 是单项式 $z^aw^b$，两个角变量的指数分别为 $(a-p)t$ 和 $(b-q)s$。非零整数频率在一整圈上的积分为零；若 $a=p$ 且 $b=q$，两个积分都给出 $2\pi$，半径因子也恰好抵消。逐项计算便得
$$
c_{0,0}(f)=2,\qquad c_{2,-1}(f)=1,\qquad c_{-2,1}(f)=-3,
$$
其余系数全部为零。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 在 $P_-$ 上有 $|zw|<1$，因而
$$
\frac1{1-zw}=\sum_{k=0}^\infty z^kw^k.
$$
对 $K(a,b)\subset P_-$，有 $b_1b_2<1$，故该级数在 $K(a,b)$ 上一致绝对收敛。由定理 3.3 的唯一性，$c_{p,q}=1$ 当 $p=q\ge0$，其余为零。

在 $P_+$ 上有 $|zw|>1$，这时应先提出 $-(zw)^{-1}$：
$$
\frac1{1-zw}=-\frac{(zw)^{-1}}{1-(zw)^{-1}}
=-\sum_{k=1}^\infty z^{-k}w^{-k}.
$$
在 $K(a,b)\subset P_+$ 上，几何级数的比值的模至多为 $(a_1a_2)^{-1}<1$。同样由定理 3.3，$c_{p,q}=-1$ 当 $p=q\le-1$，其余为零。

命题 3.2 要求换半径的全程都处在同一个全纯的圆环直积内。一个圆环直积若同时包含 $P_-$ 和 $P_+$，两个半径区间都必须包含 $1$，从而包含 $(1,1)$。若一个全纯函数 $F$ 在这个连通的直积上延拓了分式，由第二章定理 2.9，$(1-zw)F=1$ 会在整个直积上成立；在 $(1,1)$ 处矛盾。因此不能用命题 3.2 把这两组半径连起来。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 由半径的严格不等式，$0<\lambda<1$。定理 3.3 的式 (3.3) 给出
$$
\sup_K |c_\alpha(f)z^\alpha|\le M\lambda^{\sum_{j=1}^n|\alpha_j|}.
$$
由定理 3.3，误差可按余项逐项估计。每个被截去的 $\alpha$ 至少有一个坐标满足 $|\alpha_j|>N$。把这些坐标分别计数，即使有重复也仍给出上界：
$$
\begin{aligned}
\sup_K|f-S_N|
&\le M\sum_{j=1}^n
\left(\sum_{|k|>N}\lambda^{|k|}\right)
\left(\sum_{k\in\mathbb Z}\lambda^{|k|}\right)^{n-1}\\
&=nM\frac{2\lambda^{N+1}}{1-\lambda}
\left(\frac{1+\lambda}{1-\lambda}\right)^{n-1}.
\end{aligned}
$$
第一种和只数绝对值大于 $N$ 的正负整数，第二种和还含零次项 $1$，所以两个几何级数的分子不同。$n=1$ 时，其余坐标的乘积取 $1$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 固定第二个半径为题给的 $\sigma$，让第一个半径取任意 $0<\rho<\delta$。由命题 3.2 的式 (3.2) 和题设上界，
$$
|c_{p,q}(f)|\le C\rho^{-m-p}\sigma^{-q}.
$$
左侧与 $\rho$ 无关。如果 $p<-m$，则 $-m-p>0$，令 $\rho\downarrow0$，得到 $c_{p,q}(f)=0$。这里只需要在第二个坐标的一个圆周上控制函数，因为改变第一个半径不会改变系数。

令 $g(z,w)=z^mf(z,w)$。直接代入式 (3.1) 得到 $c_{p,q}(g)=c_{p-m,q}(f)$。当 $p<0$ 时，$p-m<-m$，所以 $g$ 的第一个坐标没有负幂。由命题 3.4，$g$ 全纯延拓到所要求的直积。临界指数 $p=-m$ 不一定消失：取 $f(z,w)=z^{-m}$，它满足题设，而 $c_{-m,0}(f)=1$。当 $m=0$ 时，这个反例就是常数函数 $1$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 取 $0<\rho<\varepsilon$。对每个整数 $p<0$，定义
$$
g_p(w)=\frac1{2\pi i}\int_{|\zeta|=\rho}
f(\zeta,w)\zeta^{-p-1}\,d\zeta,\qquad w\in A(1,3).
$$
当 $w\in B$ 时，可以把积分中的 $f$ 换成 $G$。因为 $-p-1\ge0$，新的被积函数关于 $\zeta$ 在闭圆盘 $|\zeta|\le\rho$ 的开邻域内全纯，所以 $g_p(w)=0$。

接下来说明 $g_p$ 在整个 $A(1,3)$ 上全纯。任取 $w_*\in A(1,3)$，选 $s>0$，使闭圆盘 $|\xi-w_*|\le s$ 包含于这个圆环。固定 $|\zeta|=\rho$，对 $f(\zeta,\,\cdot\,)$ 用圆盘 Cauchy 公式。再对 $\zeta$ 积分，交换两个连续被积函数的圆周积分，得到
$$
g_p(w)=\frac1{2\pi i}\int_{|\xi-w_*|=s}\frac{g_p(\xi)}{\xi-w}\,d\xi,
\qquad |w-w_*|<s .
$$
将积分核按 $(w-w_*)/(\xi-w_*)$ 展开，在较小闭圆盘上一致绝对收敛，逐项积分就给出 $g_p$ 的局部幂级数，故它在 $w_*$ 附近全纯。

现在用第二章定理 2.9在一元情形的版本：连通开集上全纯的两个函数，若在非空开子集上一致，则在整个开集上一致。圆环 $A(1,3)$ 连通，$g_p$ 在其中的非空开圆盘 $B$ 上为零，故在整个圆环上为零。于是对任意整数 $q$，在式 (3.1) 中先积第一个变量，得到 $c_{p,q}(f)=0$。命题 3.4 给出整个直积上的延拓。

若只知道一条切片可以延拓，结论不成立。取 $f(z,w)=(w-w_0)/z$，则 $f(\,\cdot\,,w_0)$ 恒为零，当然可以延拓。但按定理 3.3 的唯一性，这个有限 Laurent 和有 $c_{-1,1}(f)=1$，所以由命题 3.4，不能把第一个因子换成整张圆盘。

</div>
