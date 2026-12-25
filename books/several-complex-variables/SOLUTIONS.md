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

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。**　$f$ 是多项式，可以取任意有限的 $R>r$ 应用命题 4.3。将 $f$ 代入取系数积分，
$$
c_\alpha=\frac{1}{r^\gamma}\prod_{j=1}^n
\left(\frac{1}{2\pi i}\int_{|\zeta_j-a_j|=r_j}
(\zeta_j-a_j)^{\gamma_j-\alpha_j-1}\,d\zeta_j\right)
=
\begin{cases}
1/r^\gamma,&\alpha=\gamma,\\
0,&\alpha\ne\gamma.
\end{cases}
$$
这里每个圆周因子都按命题 4.5 证明中的公式计算。在 $T(a;r)$ 上，每个 $|(\zeta_j-a_j)/r_j|$ 都等于 $1$，故 $M_r=1$。因此 $|c_\gamma|=M_r/r^\gamma$，包括 $\gamma=0$ 的情形，常数不能改小。

不能用坐标轴上的最大模替代 $M_r$。在 $n\ge2$ 时，取 $\gamma=(1,1,0,\ldots,0)$。每条过 $a$ 的坐标轴上至多有一个坐标偏离 $a$，故 $f$ 在这些轴上恒为零，但 $c_\gamma=1/(r_1r_2)>0$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。**　由定理 4.4，误差是在指标长方体以外的 Taylor 项之和。命题 4.3 将每一项在 $K(a;s)$ 上的模控制在 $M_r\prod_j q_j^{\alpha_j}$ 以内。所有指标的几何权重之和为 $\prod_j(1-q_j)^{-1}$，长方体以内的权重之和为
$$
\prod_{j=1}^n\sum_{k=0}^{N_j}q_j^k
=\prod_{j=1}^n\frac{1-q_j^{N_j+1}}{1-q_j}.
$$
两者相减，乘上 $M_r$，就是所求的误差上界。若某个 $q_j=0$，该坐标只在指数为零时贡献权重，公式仍成立。

当 $n=2$ 且 $q_1=q_2=1/2$ 时，上界是 $4M_r[1-(1-2^{-(N+1)})^2]$。用 $1-(1-x)^2=2x-x^2\le 2x$，它不超过 $8M_r\,2^{-(N+1)}$。取 $N=9$，上界不超过 $M_r/128$，因此满足要求。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。**　使用一元最大模原理的闭圆盘版本：若函数在闭圆盘的一个开邻域上全纯，则它在闭圆盘上的最大模等于圆周上的最大模。任取 $w\in K(a;r)$，固定其余坐标，在第一个坐标圆周上选一点，使 $|f|$ 不小于 $|f(w)|$。保持这个新坐标不变，再对第二个坐标做同样的选择。每一步的切片都在半径 $R_j$ 的开圆盘上全纯，包含所用的闭圆盘。这样得到一个 $T(a;r)$ 上的点，其函数模不小于 $|f(w)|$。反过来 $T(a;r)\subset K(a;r)$，故两处最大模相等。

现在固定 $z\in K(a;s)$，令 $\rho=r-s$。若 $\xi\in K(z;\rho)$，则
$$
|\xi_j-a_j|\le|\xi_j-z_j|+|z_j-a_j|\le \rho_j+s_j=r_j,
$$
所以 $K(z;\rho)\subset K(a;r)$。而 $P(z;R-s)\subset P(a;R)$，因为同一三角不等式在开圆盘内给出严格上界 $R_j$。因此可以在中心 $z$、积分半径 $\rho<R-s$ 应用命题 4.3。积分圆周积 $T(z;\rho)$ 上的最大模不超过 $M_r$，故 $|\partial^\alpha f(z)|\le\alpha!M_r/\rho^\alpha$。对所有这样的 $z$ 取上确界，得到结论。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。**　令 $c_\alpha$ 为中心 $0$ 处的 Taylor 系数。由于 $f$ 在整个 $\mathbb C^n$ 上全纯，任意正半径向量 $r$ 都可以作为命题 4.3 的积分半径。在 $T(0;r)$ 上应用增长条件，得到
$$
|c_\alpha|\le C\prod_{j=1}^n\frac{(1+r_j)^{m_j}}{r_j^{\alpha_j}}.
$$
若某个 $\alpha_k>m_k$，固定其余半径为 $1$，只令 $r_k\to\infty$。右端趋于零，因为 $(1+r_k)^{m_k}/r_k^{\alpha_k}$ 趋于零。左端与 $r_k$ 无关，所以 $c_\alpha=0$。这一步需要分别改变半径，才能分别限制各个坐标上的次数。

于是只有满足 $\alpha_j\le m_j$ 对所有 $j$ 都成立的有限多个系数可能非零。定理 4.4 可在任意大的有限多圆盘上应用，因此 $f$ 在整个 $\mathbb C^n$ 上等于这个有限和。反过来，对这样的多项式，每个单项式都满足 $|z^\alpha|\le\prod_j(1+|z_j|)^{m_j}$。取 $C$ 为所有系数绝对值之和再加 $1$，由三角不等式得到所需估计。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。**　写 $c_{p,q}$ 为 $f$ 在原点的 Taylor 系数。对固定的 $\theta$，把旋转后的坐标代入定理 4.4 的展开，所得系数为 $e^{i(p-2q)\theta}c_{p,q}$。旋转不改变坐标的模，故这一展开仍在每个内部圆周积上一致收敛。它表示同一个 $f$，因此命题 4.5 给出
$$
e^{i(p-2q)\theta}c_{p,q}=c_{p,q}
\qquad\text{对所有 }\theta\in\mathbb R.
$$
若 $p\ne2q$，取 $\theta=\pi/(p-2q)$，便有 $c_{p,q}=0$。剩下的项都是 $(z_1^2z_2)^q$ 的倍数。

令 $g(w)=\sum_{q\ge0}c_{2q,q}w^q$。给定 $0\le\rho<1$，选 $\rho^{1/3}<t<1$。由命题 4.3，在 $|w|\le\rho$ 上，
$$
|c_{2q,q}w^q|\le M_{(t,t)}(\rho/t^3)^q.
$$
这给出单位圆盘内每个紧子圆盘上的绝对一致收敛。由一元幂级数的基本定理，在开圆盘内绝对收敛的幂级数在那里表示全纯函数，故 $g$ 在单位圆盘内全纯。代回 $w=z_1^2z_2$，由定理 4.4 得到 $f(z)=g(z_1^2z_2)$。

最后，每个 $|w|<1$ 都能写成这样的乘积：选实数 $u$ 满足 $\sqrt{|w|}<u<1$，取 $z_1=u,\ z_2=w/u^2$。这两个坐标都在单位圆盘内，所以所求的 $g(w)$ 必须等于 $f(u,w/u^2)$，从而 $g$ 唯一。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解**

固定 $z\in\Delta$。函数 $h_z(\zeta)=1/(2-z-\zeta)$ 在 $\Delta$ 上全纯，因为 $|z+\zeta|\le |z|+|\zeta|<2$。因此它在闭圆盘 $|\zeta|\le\rho$ 的一个开邻域上全纯。若 $|w|<\rho$，一变量 Cauchy 公式给出
$$
\frac{1}{2\pi i}\int_{C_\rho}\frac{h_z(\zeta)}{\zeta-w}\,d\zeta
=h_z(w)=\frac{1}{2-z-w}.
$$
若 $|w|>\rho$，则 $\zeta=w$ 在闭圆盘之外。整个被积函数在包含闭圆盘的开圆盘 $\{|\zeta|<|w|\}$ 上全纯，由一变量 Cauchy 定理，积分为 $0$。

定理 5.3 只在 $|w|<\rho$ 时用半径 $\rho$ 的积分计算延拓。对 $|w|>\rho$ 的点，应另选一个大于 $|w|$ 的半径，此时 $w$ 才在积分圆周内。若 $|w|=\rho$，被积函数在积分路径上的 $\zeta=w$ 处有极点，因为 $h_z(w)\ne0$，所以式 (5.1) 不定义普通的圆周积分。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解**

对 $|w|<\rho$，展开
$$
\frac{1}{\zeta-w}=\sum_{n=0}^{\infty}\frac{w^n}{\zeta^{n+1}},
\qquad \zeta\in C_\rho.
$$
这是在圆周上一致收敛的几何级数。对 $j=1,2$，再乘上 $\zeta^{-j}$ 并逐项积分，出现的都是 $\zeta^{-j-n-1}$。每一项在去心平面上都有原函数 $\zeta^{-j-n}/(-j-n)$，所以沿 $C_\rho$ 的积分为零。另一方面，固定 $z\in\Delta$，函数 $\zeta\mapsto q(z)/(1-z\zeta)$ 在 $\Delta$ 上全纯。由一变量 Cauchy 公式，
$$
(T_\rho g)(z,w)=\frac{q(z)}{1-zw}
\qquad ((z,w)\in P_\rho).
$$

如果存在题设的全纯函数 $f$，定理 5.3 给出它在 $P$ 上的延拓，并说明延拓在 $P_\rho$ 上等于刚算出的积分。因此，对每个 $z\in\Delta$ 和每个 $b<|w|<\rho$，有
$$
\frac{\alpha(z)}{w^2}+\frac{\beta(z)}{w}=0.
$$
乘以 $w^2$ 后，在这个圆环中取两个不同的 $w$，两式相减即得 $\beta(z)=0$，再代回得 $\alpha(z)=0$。反过来，若 $\alpha=\beta=0$ 于 $\Delta$，则 $q(z)/(1-zw)$ 本身就在 $P$ 上全纯，限制到 $H_{a,b}$ 即可。故充要条件是 $\alpha,\beta$ 都恒为零，$q$ 无须满足额外条件。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解**

对固定的 $k\ge1$，在 $\Delta\times C_{\rho_0}$ 上令 $g_k(z,\zeta)=\zeta^k g(z,\zeta)$。它连续，且固定 $\zeta$ 后关于 $z$ 在 $\Delta$ 上全纯。命题 5.2 说明 $T_{\rho_0}g_k$ 在 $\Delta\times\Delta_{\rho_0}$ 上全纯。取 $w=0$，所得切片就是 $L_k$，所以 $L_k$ 在 $\Delta$ 上全纯。

若 $g$ 有全纯延拓 $G$，则对每个固定的 $z\in\Delta$，$\zeta^{k-1}G(z,\zeta)$ 在整个 $\Delta$ 上全纯，而在 $C_{\rho_0}$ 上等于 $\zeta^{k-1}g(z,\zeta)$。一变量 Cauchy 定理给出 $L_k(z)=0$，特别是在 $E$ 上为零。

反过来，设所有 $L_k$ 都在 $E$ 上为零。因为 $\Delta$ 连通，而 $E$ 在其中有聚点，一变量恒等原理给出 $L_k\equiv0$。对固定的 $z\in\Delta$，函数 $g(z,\cdot)$ 在整个圆环 $A_b$ 上全纯。用一变量 Laurent 展开定理：这样的函数在圆环上等于其 Laurent 级数，且第 $n$ 个系数为
$$
a_n(z)=\frac{1}{2\pi i}\int_{C_\sigma}
\frac{g(z,\zeta)}{\zeta^{n+1}}\,d\zeta,
\qquad n\in\mathbb Z,
$$
其中可取任意 $b<\sigma<1$。取 $\sigma=\rho_0$ 可见 $a_{-k}=L_k$，故负次系数全部消失。

对任意 $b<\sigma<1$，把 $g$ 的圆周限制代入命题 5.2，得到在 $P_\sigma$ 上全纯的 $G_\sigma$。在 $|w|<\sigma$ 时展开 $1/(\zeta-w)$，由圆周上的一致收敛可以逐项积分，得到
$$
G_\sigma(z,w)=\sum_{n=0}^{\infty}a_n(z)w^n.
$$
系数与 $\sigma$ 无关，所以不同的 $G_\sigma$ 在公共的圆盘积上一致。对每个 $(z,w)\in P$ 取 $\sigma>\max\{b,|w|\}$，以 $G_\sigma(z,w)$ 定义 $G(z,w)$；它局部等于某个全纯的 $G_\sigma$，因而在 $P$ 上全纯。若 $(z,w)\in U$，上式就是去掉零的负次项后的 Laurent 展开，故 $G(z,w)=g(z,w)$。这就给出了所求延拓。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解**

圆周积 $\{|z|=c,\ |w|=\rho\}$ 是 $U$ 内的紧集，所以 $M$ 存在，且在这个集合上 $F=f$。固定 $|z|\le c$，函数 $F(z,\cdot)$ 在包含闭圆盘 $|w|\le\rho$ 的开集 $\Delta$ 上全纯。由一变量最大模原理，
$$
|F(z,w)|\le\max_{|\zeta|=\rho}|F(z,\zeta)|
\qquad (|w|\le\rho).
$$
对每个 $|\zeta|=\rho$，函数 $F(\cdot,\zeta)$ 同样在包含闭圆盘 $|z|\le c$ 的开集 $\Delta$ 上全纯。再用一次最大模原理，将 $|F(z,\zeta)|$ 从上方估计为 $\max_{|\xi|=c}|F(\xi,\zeta)|\le M$。这就得到所求的界。

第四章命题 4.3 的系数公式适用于在闭圆盘积的一个开邻域上全纯的函数：圆心处的 Taylor 系数由两条边圆周上的迭代 Cauchy 积分给出。这里整个闭圆盘积包含在 $P$ 内，因而对 $m,n\ge0$，
$$
A_{mn}=\frac{1}{(2\pi i)^2}
\int_{|\xi|=c}\int_{|\zeta|=\rho}
\frac{f(\xi,\zeta)}{\xi^{m+1}\zeta^{n+1}}
\,d\zeta\,d\xi.
$$
两条圆周均取逆时针方向；积分中用 $f$ 代替 $F$，因为圆周积位于 $U$。用圆周长度估计积分的模，得到
$$
|A_{mn}|\le
\frac{(2\pi c)(2\pi\rho)}{(2\pi)^2}\,
\frac{M}{c^{m+1}\rho^{n+1}}
=\frac{M}{c^m\rho^n}.
$$

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解**

充要条件是 $z_*w_*\ne1$。在 $P$ 中总有 $|zw|<1$，所以 $1/(1-zw)$ 在 $P$ 上全纯。它在 $H_{a,b}$ 上等于 $f$，故由定理 5.3 的唯一性，它就是 $F$。

若 $z_*w_*\ne1$，由分母的连续性，可取 $p$ 的开邻域 $N$，使 $1-zw$ 在 $N$ 中处处不为零。在 $N$ 上用同一个式子定义 $G$ 即可。

若 $z_*w_*=1$，因为 $p\in\partial P$，有 $|z_*|\le1$、$|w_*|\le1$。对 $0<t<1$，点 $(tz_*,tw_*)$ 在 $P$ 内，并在 $t\uparrow1$ 时趋于 $p$。假如所求的 $N,G$ 存在，这些点最终都在 $N\cap P$ 中，因而
$$
G(tz_*,tw_*)=F(tz_*,tw_*)=\frac{1}{1-t^2}.
$$
右边趋于无穷，与 $G$ 在 $p$ 处连续矛盾。因此这样的邻域延拓不存在。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 总有 $K\subseteq\widehat K_D$。若 $p\in D\setminus K$，对每个 $q\in K$，选一个坐标 $j(q)$ 使 $p_{j(q)}\ne q_{j(q)}$。定义多项式
$$
P(z)=\prod_{q\in K}\bigl(z_{j(q)}-q_{j(q)}\bigr).
$$
它在每个 $q\in K$ 处至少有一个因子为零，但在 $p$ 处没有零因子。所以 $|P(p)|>\max_K|P|=0$，排除 $p$。因此有限集的全纯凸包就是它自己。例如取单位圆盘内的 $K=\{-1/2,1/2\}$，其实凸包是整个线段 $[-1/2,1/2]$，而全纯凸包仅有两个端点。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 设 $f\in\mathcal O(D)$。对 $|w|\le s$，先固定 $w$，在 $|z|\le r$ 用最大模原理，得
$$
|f(z,w)|\le\max_{|\zeta|=r}|f(\zeta,w)|.
$$
对每个 $|\zeta|=r$ 再固定 $\zeta$，在 $|w|\le s$ 用最大模原理，得 $|f(\zeta,w)|\le\max_{|\eta|=s}|f(\zeta,\eta)|$。两者接起来给 $|f(z,w)|\le\max_K|f|$，于是闭圆盘积含在凸包中。反之，坐标函数 $z$、$w$ 都全纯，且在 $K$ 上模的最大值分别为 $r,s$。超出任一闭圆盘的点会被相应坐标函数排除。因此 $\widehat K_D=\{|z|\le r,\ |w|\le s\}$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 取 $L(z,w)=\bar a z+2\bar b w$。边界点满足 $|a|^2+2|b|^2=1$，因而加权 Cauchy–Schwarz 给
$$
|L(z,w)|
\le\sqrt{|a|^2+2|b|^2}\sqrt{|z|^2+2|w|^2}
<1\qquad ((z,w)\in D).
$$
所以 $1-L$ 在 $D$ 上不为零，$f=1/(1-L)$ 在 $D$ 上全纯。沿 $(z,w)=(ta,tb)$，$0<t<1$，有 $L(ta,tb)=t$，故 $f(ta,tb)=1/(1-t)\to+\infty$。该径向路径在 $D$ 内趋于 $p$，于是不存在在 $p$ 附近全纯、且与该函数在域内交叠处一致的延拓。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 对 $f\in\mathcal O(D)$，固定任一 $|z|=a$，函数 $f(z,\cdot)$ 在 $\Delta$ 内全纯。最大模原理给 $|f(z,w)|\le\max_{|\eta|=b}|f(z,\eta)|$ 对 $|w|\le b$ 成立，所以集合 $\{|z|=a,\ |w|\le b\}$ 包含在凸包中。反向分别测试 $z,1/z,w$。这些函数在 $K$ 上的最大模依次是 $a,1/a,b$；它们强制
$$
|z|\le a,\qquad |z|^{-1}\le a^{-1},\qquad |w|\le b .
$$
前两个条件合为 $|z|=a$，得到等号。正是 $1/z$ 挡住了向较小模长的扩张；它在本题的带孔域上全纯，却不是双圆盘上的全纯函数。这就是全纯凸包依赖于环境域的具体方式。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 映射 $\gamma(\zeta)=(r\zeta,r^2\zeta^2)$ 将单位圆的边界送到 $K$，其闭圆盘像位于 $\Delta^2$，所以命题 6.2 说明 $\{(z,z^2):|z|\le r\}$ 含在凸包内。最大模原理这里只管 $\gamma$ 的像，不排除别的点也同时满足所有测试。对此用多项式 $P(z,w)=w-z^2$：它在 $K$ 上恒零，故凸包必须装在 $P=0$ 的集合中。再用坐标函数 $z$ 的最大模限制为 $r$，便得反向包含。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 令 $A=1+\|z\|^2$。从例 7.3 取 $f_j(z)=z_j$、$\epsilon=1$，得到
$$
\mathcal L_u(z;v)=\frac{A\|v\|^2-|\sum_j\overline z_jv_j|^2}{A^2}.
$$
由 Cauchy–Schwarz，分子至少为 $(A-\|z\|^2)\|v\|^2=\|v\|^2$，故对非零 $v$ 严格为正。对 $z\ne0$，单位平行方向 $v=z/\|z\|$ 的内积模平方为 $\|z\|^2$，所以读数是 $1/A^2$；若单位 $v$ 与 $z$ Hermitian 正交，则该项为零，读数为 $1/A$。在 $z=0$ 处全部单位方向的读数都是 $1$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 取 $\rho=|z|^2+|w|^4-1$，有
$$
\partial\rho(v)=\bar z\,v_z+2|w|^2\bar w\,v_w,\qquad
\mathcal L_\rho(v)=|v_z|^2+4|w|^2|v_w|^2.
$$
$\partial\rho$ 同时在两个分量为零，只可能在 $(0,0)$，它不是边界点。因此边界光滑，且 Levi 形式在整个复空间已半正定，所以在复切空间也半正定。若 $w\ne0$，整个型正定，当然强拟凸。若 $w=0$，边界点满足 $|z|=1$；此时复切条件是 $v_z=0$，在这整个复切直线上 Levi 形式为零，故正好这些点不强拟凸。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 在边界点使用平移与实正交坐标，把边界局部写成 $x_{2n}=g(x')$，使域在上方。由实凸性，$g$ 在足够小的底部凸邻域上凸：对两个底点，先分别取图像上方很小距离的两点；它们的线段在域内，且可以选邻域使线段保持在同一图柱内。将这两个距离趋于零，得到插值时图像高度不超过两端高度的线性插值。

于是 $\rho(x',x_{2n})=g(x')-x_{2n}$ 是局部定义函数，作为实函数，其 Hessian 半正定。原复坐标与这些实坐标只相差一个实仿射等距变换，所以回到原坐标后实 Hessian 仍半正定。对一个复方向 $v$，令 $v_{\mathbb R}$ 是对应实方向，$Jv_{\mathbb R}$ 是乘 $i$ 的方向，直接沿 $p+(t+is)v$ 求 Laplace 算子，得到
$$
4\mathcal L_\rho(p;v)
=D^2\rho(p)[v_{\mathbb R},v_{\mathbb R}]
+D^2\rho(p)[Jv_{\mathbb R},Jv_{\mathbb R}].
$$
右边非负，所以在复切空间上非负，给出 Levi 拟凸性。这里没有说任意定义函数的**全空间**实 Hessian 都半正定；用的是这一种从凸图得到的定义函数。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 在原点 $\partial\rho(v)=v_w$，复切条件是 $v_w=0$。整个 Levi 形式为 $|v_z|^2-\alpha|v_w|^2$，其在复切空间限制为 $|v_z|^2$，所以原点强拟凸，但整个型有负方向。换成 $\rho_K=\rho+K\rho^2$ 后，按定理 7.5 的公式，整个型为
$$
|v_z|^2+(2K-\alpha)|v_w|^2.
$$
取 $K>\alpha/2$ 恰能使它正定。到二阶为止，$\rho^2=(w+\bar w)^2$ 加上三阶及以上项，所以
$$
\rho_K
=2\Re(w+Kw^2)+|z|^2+(2K-\alpha)|w|^2+o(|z|^2+|w|^2).
$$
因此可以取 $P=w+Kw^2$。它的实部在足够小的 $\overline D\setminus\{0\}$ 中严格为负，便可用 $e^P$ 取局部峰值，用 $1/P$ 给出域内趋近边界点时的无界函数。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 令 $\rho=\Re w-|z|^{2m}$。在原点，$\partial\rho(v)=v_w/2$，所以复切空间为 $v_w=0$；$|z|^{2m}$ 对 $z$ 的混合导数是 $m^2|z|^{2m-2}$，在 $m\ge2$ 时于原点为零，故复切 Levi 型为零。

仿照例 7.6，选 $r>0$、$0<s<r^{2m}$。在 $|\zeta|=r,\,|w|<s$ 时有 $\Re w<s<|\zeta|^{2m}$，所以用这一圈上的原值
$$
F(z,w)=\frac1{2\pi i}\int_{|\zeta|=r}\frac{f(\zeta,w)}{\zeta-z}\,d\zeta
$$
可在 $|z|<r,\ |w|<s$ 得到全纯函数。对于其中 $\Re w<0$ 的点，一变量 Cauchy 公式给 $F=f$。在双圆盘与 $D_m$ 的交集中，把 $w$ 直线移到 $-s/2$ 时，实部保持低于 $|z|^{2m}$；因此交集连通，恒等原理将相等推到整个交集。$F$ 便是越过原点的延拓。

定理 7.5 要求复切型**正定**，零型不满足这个前提。况且本例靠近原点、$z\ne0$ 的边界点上仍有负的 Levi 方向：切条件允许 $v_z\ne0$，而 $\mathcal L_\rho(v)=-m^2|z|^{2m-2}|v_z|^2<0$。所以也不能把原点的一次零读数理解为整个边界邻域都 Levi 拟凸。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** 令 $F=(w_1w_2-z,w_1+w_2-3)$，基点处对 $(w_1,w_2)$ 的导数矩阵为 $\left(\begin{smallmatrix}2&1\\ 1&1\end{smallmatrix}\right)$，行列式为一。因此定理 8.2 给出选定基点处的唯一全纯解。对两式求导后在 $z=2$ 代值，得到 $2w_1'(2)+w_2'(2)=1$ 和 $w_1'(2)+w_2'(2)=0$，故导数分别是 $1,-1$。消去 $w_2$ 得 $w_1^2-3w_1+z=0$。基点处两根为 $1,2$，交换基点意味着换了 $w_1(2)$，所以给出不同的图。显式地取 $s(z)^2=9-4z$、$s(2)=1$ 的局部全纯根，则本题的 $w_1=(3-s)/2,w_2=(3+s)/2$；另一图取相反的根。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** 任取 $z_0\ne0$，复数的两个平方根 $w_0,-w_0$ 皆非零，所以 $D_w(w^2-z)=2w$ 在两点都非零。分别用定理 8.2 并缩小到公共的 $z$ 邻域，给出两图；它们的值仍不同，因为可让值域位于互不相交的两个小圆盘。每个 $z$ 的二次方程最多两根，所以这两条图包含该邻域内的全部根。若整个去心圆盘中有全纯 $h$ 满足 $h^2=z$，则 $|h(z)|=|z|^{1/2}$，在原点有界。单变量可去奇点定理给出延拓，延拓在原点为零，且由连续性仍满足 $h^2=z$。这使零阶数满足 $2\operatorname{ord}_0 h=1$，不可能。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 逐式解得 $z_2=z_1^2,w=z_1^3$，所以参数式是 $(t,t^2,t^3)$。对 $(z_2,w)$ 的导数为 $\left(\begin{smallmatrix}1&0\\-z_1&1\end{smallmatrix}\right)$，可逆，图是复曲线。在 $(1,1,1)$，原导数的两行分别为 $(-2,1,0)$ 和 $(-1,-1,1)$，故复切空间是 $\{(s,2s,3s):s\in\mathbb C\}$，也可直接从参数式求导。把第一个函数平方不改变复数等式的零集；但在零集上该函数的导数变为 $2(z_2-z_1^2)D(z_2-z_1^2)=0$。新导数的核只需满足 $h_w=h_1+h_2$，是二复维，不等于这个集合的切空间。命题 8.4 的满秩假设此时不成立。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 依定理 8.2，两者在基点附近分别是 $w=h_1(z)$ 与 $w=h_2(z)$ 的零集。在共同的小乘积邻域内，零集相同及每个 $z$ 对应的唯一值使 $h_1=h_2=:h$。由 (8.2)，$F_j=(w-h(z))V_j$，$V_j$ 全纯且在基点为相应的非零导数 $\partial_wF_j(a,b)$。缩小邻域使两者均不为零，$V_1/V_2$ 就是所求延拓。在基点值为 $\partial_wF_1(a,b)/\partial_wF_2(a,b)$。这里用到了两式均为一重零；同一个零集若有额外重数，其比值可以有真正的极点。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** 对 $F=w^2-z^5$，导数行为 $(-5z^4,2w)$，在非原点的零集点非零，故由命题 8.4 该处是复曲线。参数取 $(z,w)=(\tau^2,\tau^5)$。若 $z\ne0$，由方程令 $\tau=w/z^2$，则 $\tau^2=w^2/z^4=z$，并且 $\tau^5=\tau z^2=w$；若 $z=0$，唯一可能是原点，对应 $\tau=0$。连续逆在原点成立是因为 $|\tau|=|z|^{1/2}$。任何通过原点的非常值全纯小曲线，在两个坐标上的零阶数满足 $2\operatorname{ord}_0w=5\operatorname{ord}_0z$，故 $z$ 至少二阶、$w$ 至少五阶，速度为零。复子流形若正维则可取非零速度，若零维则原点孤立，都与此曲线的事实冲突，故原点不为子流形点。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解 9.1。** 在原点，$1+z+w$ 为单位，且 $w^2+zw+z^3$ 首一而低阶系数都在 $z=0$ 消失，故由唯一性 $U=1+z+w$、$P=w^2+zw+z^3$。若两根按重数为 $\xi_1,\xi_2$，系数给 $\xi_1+\xi_2=-z$、$\xi_1\xi_2=z^3$。于是 $s_1=-z$、$s_2=(\xi_1+\xi_2)^2-2\xi_1\xi_2=z^2-2z^3$，无须标记两根。由 $e_1=s_1$、$2e_2=e_1s_1-s_2$ 得 $e_1=-z,e_2=z^3$。$w$ 项系数为 $-e_1=z$，常数项为 $e_2=z^3$，正与原式一致。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解 9.2。** 先从 $w^5$ 减去 $w^2 P$，得到 $-a w^3-b w^2$。再减去 $-a P$，剩 $-b w^2+a^2 w+ab$。所以商为 $Q=w^2-a$，余式为 $R=-b w^2+a^2 w+ab$，次数至多二，直接相乘可回到 $w^5$。在 $z=0$ 时 $a,b$ 都为零，除数为 $w^3$，而被除式的零阶数为五，故 $g$ 的常数、一次、二次项都为零，余式整层为零，与公式相合。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解 9.3。** 一种分解是 $f=1\cdot w^2$。另一种取 $\widetilde P=w^2(w-1)$、$\widetilde U=1/(w-1)$。两多项式都是首一，两个单位都在原点附近非零，但 $\widetilde P$ 的次数为三，且在 $z=0$ 不是 $w$ 的纯幂。另一方面，若 $f(0,w)$ 在 $0$ 的零阶数为 $m$，$U(0,0)\ne0$，则 $P(0,w)=f(0,w)/U(0,w)$ 也有零阶数 $m$。若 $P$ 是次数 $m$ 的首一多项式，$P(0,w)$ 必恰等于 $w^m$；故低阶系数在零处消失。给定正确次数时，这条归一化在单位条件下自动满足。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解 9.4。** 除数的首一部分为 $w-\sin z$，余式只有常数项，代 $w=\sin z$ 得 $R(z)=\cos(\sin z)$。令 $h=\sin z$，有恒等式
$$
\cos w-\cos h=-(w-h)\int_0^1\sin(h+t(w-h))\,\mathrm dt.
$$
因此用原函数 $f$ 作除数的全纯商是 $-e^{-w}\int_0^1\sin(h+t(w-h))\,\mathrm dt$。被积函数全纯且积分区间紧，给出联合全纯函数（在小圆盘积上可用 Cauchy 公式验证）。当 $w=h$ 时商是 $-e^{-h}\sin h$，所以形式上的 $(w-h)^{-1}$ 已被分子的零因子抵消，并无极点。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解 9.5。** 两例都没有一次项，故 $s_1=0$。$P_1$ 的积为 $-z$，故 $s_2=s_1^2-2(-z)=2z$；$P_2$ 类似得 $s_2=2z^2$。重根必须同时满足 $P=\partial_wP=0$，由于 $\partial_wP=2w$，两例只能在 $z=0,w=0$，且都是二重根。对 $P_1$，若一个根能作为全纯函数通过 $z=0$，其平方要等于 $z$，与零阶数为整数矛盾；非零参数附近则可用隐函数定理。$P_2$ 的根却可以全纯选为 $w=z$ 及 $w=-z$，在零处值相同而导数不同。幂和不区分根的顺序，两例中都可全纯通过重根层，但这不约束单根是否全纯可选。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 在 $z=0$ 时，被积函数为 $-g(\zeta)/\zeta$。在每条以原点为心的圆周上，$g$ 恒定，角度因子 $e^{-i\theta}$ 的积分为零；原点奇性可积，故 $Tg(0)=0$。当 $|z|>R$，展开 $(z-\zeta)^{-1}=\sum_{\ell\ge0}\zeta^\ell/z^{\ell+1}$，在支撑上一致绝对收敛，可逐项积分。径向性使每个 $\ell\ge1$ 的项角积分为零，仅常数矩留下。因此 $(Tg)(z)=c/(\pi z)$ 在 $|z|>R$ 精确成立；因 $c\ne0$，它不可能有紧支撑。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 两个交叉导数 $\partial_{\bar z_2}\bar z_2$ 与 $\partial_{\bar z_1}\bar z_1$ 都为 $1$，故满足闭条件。对 $u_0=\bar z_1\bar z_2$ 计算得到 $\partial_{\bar z_1}u_0=\bar z_2$ 与 $\partial_{\bar z_2}u_0=\bar z_1$。若 $u$ 是同一个开集上的任意解，则 $\bar\partial(u-u_0)=0$，所以 $h=u-u_0$ 全纯；反过来加上任意全纯 $h$ 不改变两条方程。因此解恰为 $u_0+h$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 固定 $z_2$ 时，$\bar z_1\bar z_2$ 对 $\bar z_1$ 的导数确为 $\bar z_2$，因此可以解那一条方程。但完整方程还要求 $\partial_{\bar z_2}u=0$。若 $u$ 光滑，对第一条再沿 $\bar z_2$ 求导得 $1$，对第二条再沿 $\bar z_1$ 求导得 $0$，和混合偏导可换次序矛盾。等价地，$\bar\partial\alpha=-d\bar z_1\wedge d\bar z_2$ 在每一点都非零。故并非缺少恰当积分常数，而是方向处方本身矛盾。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 第一个系数只有 $\partial_{\bar z_3}$ 可能贡献新的外积因子，导数为 $1$；第二个的对应方向是 $\partial_{\bar z_2}$，导数也为 $1$。重排后 $d\bar z_3\wedge d\bar z_1\wedge d\bar z_2$ 是正号，而 $d\bar z_2\wedge d\bar z_1\wedge d\bar z_3$ 是负号，两项抵消。取
$$
u=-(z_2\bar z_1\bar z_2+\bar z_2\bar z_3)\,d\bar z_1.
$$
对系数沿 $\bar z_2$ 求导为 $-(z_2\bar z_1+\bar z_3)$，沿 $\bar z_3$ 求导为 $-\bar z_2$。按定义新因子先放左边；再把 $d\bar z_1$ 移到最前，两个负号都抵消，恰得给定 $\alpha$。沿 $\bar z_1$ 的导数项因重复外积而为零。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 两个截断仅依赖第二坐标，均不改变输入关于 $z_1$ 的全纯性。沿第二变量积分时，支持一致包含在某一小于原圆盘的紧集上，第十章的求导理由允许把 $\partial_{\bar z_1}$ 带入积分；因它对被积系数给零，故 $\partial_{\bar z_1}U=\partial_{\bar z_1}V=0$。在小圆盘处两截断都是一，因此 (10.2) 给 $\partial_{\bar z_2}U=g=\partial_{\bar z_2}V$。于是 $U-V$ 的两个反全纯导数都为零，由多圆盘 Cauchy 公式所给的光滑判据，它是双变量全纯函数。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 由 $\bar\partial^2=0$，$\alpha$ 闭，且 $\psi$ 本身是一份紧支撑解。定理 11.1 的唯一性迫使 (11.1) 算得的解就是 $\psi$。因为 $\alpha$ 在 $\psi$ 恒为一的原点邻域为零，原点在 $\operatorname{supp}\psi$ 内却不在 $\operatorname{supp}\alpha$ 内。另外，在 $\psi$ 的支撑之外的一切邻域上它及各导数为零，所以 $\operatorname{supp}\alpha\subseteq\operatorname{supp}\psi$。合起来是真包含。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 若 $u$ 紧支撑且 $\partial_{\bar\zeta}u=g$，则 $\zeta^\ell g=\partial_{\bar\zeta}(\zeta^\ell u)$。对两实导数用紧支撑分部积分，得到每个矩均为零。反过来取 $R$ 使 $g$ 支撑于 $|\zeta|\le R$。对 $|z|>R$，(10.1) 的核展开为一致绝对收敛的几何级数，因此
$$
(Tg)(z)=\frac1\pi\sum_{\ell=0}^\infty z^{-\ell-1}
\int_{\mathbb C}\zeta^\ell g(\zeta)\,dA(\zeta)=0 .
$$
于是 $Tg$ 不仅由引理 10.1 解方程，还是所需紧支撑函数。只检验 $\ell=0$ 并不足以排除其他 Laurent 尾项。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 固定 $\ell\ge0$，令 $M_\ell(z')=\int\zeta^\ell a_1(\zeta,z')\,dA(\zeta)$。被积函数在 $\zeta$ 中支撑一致有界，故可带入参数导数。对于 $j\ge2$，闭性给出
$$
\partial_{\bar z_j}M_\ell
=\int \zeta^\ell\,\partial_{\bar\zeta}a_j(\zeta,z')\,dA(\zeta)
=\int\partial_{\bar\zeta}\bigl(\zeta^\ell a_j(\zeta,z')\bigr)\,dA(\zeta)=0.
$$
最后一步是平面紧支撑分部积分。因此 $M_\ell$ 关于 $z'$ 全纯，同时其支撑包含在 $\alpha$ 支撑集的有界投影中。因为 $n-1\ge1$，这个投影的外部含非空开集，恒等原理使 $M_\ell$ 恒为零。这独立解释了一维尾项为何被兼容条件消掉。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 去掉闭壳后，剩下 $\{\|z\|<1\}$ 和 $\{2<\|z\|<3\}$，这两个非空开集相互分离。各部分上的常函数均全纯，故在不连通补集上拼成的 $f$ 是全纯函数。若它延拓到连通的半径三开球，则由内侧开球上的值为零和恒等原理，延拓必须处处为零；但它在外侧环形区域应为一，矛盾。缺失的前提正是 $\Omega\setminus K$ 连通，并非 $K$ 不够小或不光滑。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 若 $p$ 为某个全纯函数 $f$ 的孤立零点，取充分小的开球 $B$ 绕 $p$，使 $f$ 在 $B\setminus\{p\}$ 无零点。$1/f$ 在穿孔球内全纯，穿孔球连通，故定理 11.2 给其在 $B$ 上的全纯延拓 $G$。在非空开集 $B\setminus\{p\}$ 有 $fG=1$，于是按恒等原理在整个 $B$ 成立；然而 $f(p)G(p)=0$，矛盾。多个函数时，一个函数可能在不属于公共零集的点上单独为零，没有可逐分量应用的倒数。例如坐标函数 $z_1,\ldots,z_n$ 的公共零集恰为原点，但各自的零集是一张超平面。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 取 $\alpha=(2,1)$，在多圆盘的平方范数为 $\pi^2/((2+1)(1+1))=\pi^2/6$；在球上的平方范数为 $\pi^2\,(2!1!)/(2+3)!=\pi^2/60$。相应的归一化是 $(\sqrt6/\pi)z_1^2z_2$ 和 $(\sqrt{60}/\pi)z_1^2z_2$。球的积分域更小，同一个单项式的平方范数也更小。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 用 (12.3) 和 $K_{\mathbb D}(z,w)=\pi^{-1}(1-z\bar w)^{-2}$，最大值为 $\sqrt{K(1/2,1/2)}=4/(3\sqrt\pi)$。取 $f(z)=K(z,1/2)/\sqrt{K(1/2,1/2)}=\frac{3}{4\sqrt\pi}(1-z/2)^{-2}$。其平方范数为一（因核的平方范数等于对角值），在 $z=1/2$ 的取值便是上述上界。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 核的展开为 $\pi^{-2}\sum_{j,k\ge0}(j+1)(k+1)z_1^j z_2^k\bar w_1^j\bar w_2^k$。固定 $z\in\mathbb D^2$ 后，在全部 $w\in\mathbb D^2$ 这个级数一致绝对收敛，可乘 $w_1^2w_2$ 并逐项积分。角度积分迫使 $(j,k)=(2,1)$，留下系数 $(3\cdot2)/\pi^2$ 乘 $\|w_1^2w_2\|_2^2=\pi^2/6$，结果恰是 $z_1^2z_2$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 多圆盘的对角值在原点为 $1/\pi^2$，球的是 $2/\pi^2$。它们恰各等于体积的倒数：取 $\alpha=0$ 的积分分别给 $\pi^2,\pi^2/2$，只有常数基函数在零点非零。但体积和核值都取决于坐标缩放。例如圆盘 $\mathbb D$ 与 $2\mathbb D$ 由倍乘双全纯等价；通过常数项范数，它们的原点核值分别为 $1/\pi$、$1/(4\pi)$。所以原点的数值差不单独排除等价。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 大域中任取 $\|f\|_{L^2(\Omega_2)}\le1$ 的全纯函数。限制到小域不改 $f(w)$，并使平方积分不增，因而它在 (12.3) 的小域上确界的可选范围中。对大域的 $f$ 取上确界便得所需不等式。取 $\Omega_1=\mathbb D,\Omega_2=2\mathbb D,w=0$，原点核值分别是 $1/\pi$ 与 $1/(4\pi)$，严格大于。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 映射 $F(z)=(z_1/2,z_2/3)$ 把 $P$ 变成单位多圆盘，$J_F=1/6$。由 (13.1)，$K_P(0,0)=1/(36\pi^2)$；由 (13.2)，$G_P(0)=\operatorname{diag}(2/4,2/9)$，行列式为 $1/9$。两者相除为 $4\pi^2$，与单位多圆盘相同。核值、各个度量元都变了，但行列式和核各乘了 $1/36$，在商里消掉。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 从 (13.1) 在 $z=w=0$ 处得到 $K_{\mathbb B^n}(0,0)=|J_F(0)|^2 K_{\mathbb B^n}(a,a)$。两个核值分别为 $n!/\pi^n$ 和 $(n!/\pi^n)(1-\|a\|^2)^{-(n+1)}$，故 $|J_F(0)|^2=(1-\|a\|^2)^{n+1}$，即 $|J_F(0)|=(1-\|a\|^2)^{(n+1)/2}$。这只确定行列式的模，不确定它的复相位或整个导数矩阵。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 设放大倍数 $c$。实维数为四，球体积变为 $c^4\pi^2/2$；令它等于 $\pi^2$，得 $c=2^{1/4}$。映射 $z\mapsto z/c$ 的复行列式是 $c^{-2}$，原点核值变为 $c^{-4}(2/\pi^2)=1/\pi^2$，与多圆盘相同。放大球和单位球双全纯等价，所以其 $\mathcal B=9\pi^2/2$ 仍与多圆盘的 $4\pi^2$ 不同；不可能存在所求等价。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 半径上令 $z=s e_1$，用 $s$ 作参数，式 (13.3) 给 $g_z(e_1)=(n+1)/(1-s^2)^2$，故长度为 $\sqrt{n+1}\int_0^r(1-s^2)^{-1}ds=\sqrt{n+1}\operatorname{artanh}r$。若任意曲线为 $z(t)$，设 $u(t)=\|z(t)\|$，则几乎处处有 $\|z'\|\ge|u'|$；在 $u>0$ 时还有 $|\sum_j\bar z_j z_j'|\ge u|u'|$，这在 $u=0$ 时右侧为零也成立。代入 (13.3)，速度至少是 $\sqrt{n+1}|u'|/(1-u^2)$。积分并将绝对值移至积分外，得到不小于 $\sqrt{n+1}|\operatorname{artanh}u_{\rm end}-\operatorname{artanh}u_{\rm start}|$，恰是半径的长度。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 对积域 $\Omega\times\Gamma$，候选核
$K_\Omega(z,w)K_\Gamma(\zeta,\eta)$ 在 $(w,\eta)$ 的共轭函数是两个 $L^2$ 表示元的积，故在积域平方可积。给定 $f\in A^2(\Omega\times\Gamma)$，与这个核相乘后的积分因 Cauchy–Schwarz 绝对可积，可用 Fubini。先对 $w$ 积分，几乎每个 $\eta$ 的切片都属于 $A^2(\Omega)$，故得 $f(z,\eta)$；对固定 $z$，用 $\Omega$ 内一个小多圆盘的取值平方界并再对 $\eta$ 积分，可知这一切片属于 $A^2(\Gamma)$，再用它的重现公式便得 $f(z,\zeta)$。所以候选核就是积域核。它的对角值相乘、对数相加，复 Hessian 为两个矩阵的块对角直和，故 $\mathcal B$ 也相乘。于是 $\mathbb B^2\times\mathbb D$ 的常数为 $(9\pi^2/2)(2\pi)=9\pi^3$，$\mathbb B^3$ 则为 $(4^3/3!)\pi^3=(32/3)\pi^3$，不相等，排除双全纯等价。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 取 $0<r<1$，在 $|\zeta|\le r$ 上令 $z=\zeta$、$w=e^{-\epsilon}$，其中 $0<\epsilon\le1/4$。这是解析圆盘，且 $e^{-\epsilon}<e^{|\zeta|^2}$，故整盘在域内。在 $|\zeta|=r$ 的边缘，允许的半径是 $e^{r^2}>1$，所以连同 $\epsilon=0$ 的极限边缘也落在固定的域内紧集。中心却趋近 $(0,1)$，是侧面边界点。若有 psh 穷竭，边缘取值一致有上界，次平均不等式使中心值也有上界，中心就不得离开所有紧次水平集，矛盾。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 记 $a=\partial\phi(z)v$。将 $\partial\bar\partial$ 逐项作用于 $e^{2\phi}w\bar w$，除去公共因子 $e^{2\phi}$，得到
$$
|u|^2+2w a\bar u+2\bar w\bar a u
  +|w|^2(4|a|^2+2L_\phi(z;v)).
$$
前四个不含 $L_\phi$ 的项配成 $|u+2wa|^2$，给 (14.4)。沿复切空间，$u=-2wa$，故这一平方为零；在边界 $|w|^2e^{2\phi}=1$，剩下 $2L_\phi(z;v)$。而 $\phi(z)+\log|w|$ 的 Levi 形式只贡献 $L_\phi$，所以两个定义函数在复切上的比例恰为二。法向方向不必满足同一比例，因为那里平方项未必为零。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 写方向为 $(v,u)$。Levi 形式为 $|v|^2+m^2|w|^{2m-2}|u|^2$，复切条件是 $\bar z v+m|w|^{2m-2}\bar w u=0$。在 $w\ne0$ 时两个系数皆正，故在所有非零复切向量上严格正。在 $w=0$ 的边界点，$|z|=1$，复切条件迫使 $v=0$。若 $m>1$，余下的 $w$ 方向系数为零，故这里仅弱拟凸；若 $m=1$，$\partial_w\partial_{\bar w}|w|^2=1$ 即使在零处也成立，于是仍严格正。这对应了单位球没有弱拟凸点。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 在底空间取 $\zeta\mapsto(\zeta,\epsilon,0,\ldots,0)$，其中 $|\zeta|\le1/2$、$0<\epsilon\le1/4$。圆盘避开原点，且整盘模长不超过 $\sqrt{(1/2)^2+(1/4)^2}<1$。边缘的模长至少为 $1/2$，所以留在去心球内固定的紧环带，而中心 $(0,\epsilon,0,\ldots)$ 趋向被去掉的原点。由次平均不等式，这个底域没有连续 psh 穷竭。若 $\Omega_\phi=D\times\mathbb D$ 拟凸，将穷竭限制到闭截面 $w=0$ 就会给出底域的穷竭，同样矛盾。纤维几何不能补上底域自己的缺口。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 直接计算
$$
L_\phi(z;v)=\frac{a}{(1+|z|^2)^2}
          \big((1+|z|^2)|v|^2-|\bar z\cdot v|^2\big).
$$
由 Cauchy–Schwarz，括号在 $v\ne0$ 时至少为 $|v|^2>0$，故 $\phi$ 多重次调和恰在 $a\ge0$。底域 $\mathbb C^n$ 的 $|z|^2$ 是 psh 穷竭，代入 (14.3) 得
$$
|z|^2-\log\big(1-|w|^2(1+|z|^2)^{2a}\big).
$$
当 $a\ge0$ 时这是所需穷竭；当 $a<0$ 时，底域虽拟凸，负 Levi 方向仍由定理 14.1 排除总域的拟凸性。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 令 $s=|z|^2$，范数平方为 $\pi\int_0^1 s^j(1-s)\,ds=\pi/((j+1)(j+2))$。于是核是
$$
\frac1\pi\sum_{j\ge0}(j+1)(j+2)(z\bar\zeta)^j
=\frac2\pi(1-z\bar\zeta)^{-3}.
$$
原点处只剩常量基元，$K(0,0)=2/\pi$，正是 $\|1\|^2=\pi/2$ 的倒数。这一步检验了权没有被除去一个整体常数（从而换了测度的归一化）。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 对 $(0,w)$，$s=1$、$q=|w|^2$，所以
$$
K((0,w),(0,w))=\frac{3-|w|^2}{2\pi^2(1-|w|^2)^3}.
$$
当 $|w|\to1$ 时分子趋于二，主幂次是 $-3$。对 $(z,0)$，$q=0$、$s=1-|z|^2$，故
$$
K((z,0),(z,0))=\frac{3}{2\pi^2}(1-|z|^2)^{-5/2}.
$$
当 $|z|\to1$，主幂次是 $-5/2$。第一个极限点 $w\ne0$，是严格拟凸点；第二个极限点在 $w=0$，是弱点；用了对应的两个不同边界参数，不把两个位置视为拥有同样的切 Levi 形式。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 先在纤维内积 $|w|^{2k}$，得 $\pi(1-|z|^2)^{(k+1)/m}/(k+1)$，再沿底圆盘令 $s=|z|^2$，得到
$$
\|z^j w^k\|^2=\frac{\pi^2}{k+1}\int_0^1s^j(1-s)^{(k+1)/m}\,ds .
$$
对于 $m=2,j=1,k=1$，指数是 $1$，后一个积分为 $\int_0^1 s(1-s)ds=1/6$，故结果为 $\pi^2/12$。如果把权指数误用成 $k/m$，这里就会得到不同的 Beta 积分，不能与直接纤维面积核对。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 权指数记为 $\alpha_k=2(k+1)$。对平面的高斯权 $e^{-\alpha_k|z|^2}$，极坐标与 $s=\alpha_k|z|^2$ 给
$$
\int_{\mathbb C}|z|^{2j}e^{-\alpha_k|z|^2}\,dA
=\frac{\pi j!}{\alpha_k^{j+1}}.
$$
因此由角向正交与 Taylor 展开，底域核为 $K_k(z,\zeta)=\frac{\alpha_k}{\pi}e^{\alpha_k z\bar\zeta}$。置 $q=e^{2z\bar\zeta}w\bar\eta$，由于两点是内点，
$$
|q|< e^{2\Re(z\bar\zeta)-|z|^2-|\zeta|^2}=e^{-|z-\zeta|^2}\le1.
$$
故整域核为
$$
\frac{2}{\pi^2}e^{2z\bar\zeta}\sum_{k\ge0}(k+1)^2q^k
=\frac{2}{\pi^2}e^{2z\bar\zeta}\frac{1+q}{(1-q)^3}.
$$
无界底域不妨碍这个分解；高斯权正是纤维体积在底变量中附带的因子。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 令纤维坐标均为零时，(15.2) 仅留下 $k=0$，故核为 $K_0(z,\zeta)/\pi$，底域权是 $R^2$。在两纤维坐标处各求一次所给导数，然后置零，恰好留下 $k=1$，所以混合导数为 $2K_1(z,\zeta)/\pi$，底域权是 $R^4$。局部一致收敛保证这里的幂级数可按变量提系数。比如单位二维球的底圆盘，$R^2=1-|z|^2$，两个加权核由 (15.3) 分别给 $2/(\pi(1-z\bar\zeta)^3)$ 与 $3/(\pi(1-z\bar\zeta)^4)$，它们并不相同。把整域核误当积域核，会漏掉权随纤维次数改变这一点。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 三个系数为 $1,2,-1$，所以 Hardy 范数平方是 $1+4+1=6$。边界值是 $1+2\zeta_1-\zeta_1\zeta_2$；常数项没有径向误差，另两项的次数分别为一和二。正交性给
$$
\|f(r\cdot)-f^\partial\|_2^2=4(1-r)^2+(1-r^2)^2.
$$
取 $r=1/2$，得到 $1+9/16=25/16$。也可直接写出误差为 $-\zeta_1+(3/4)\zeta_1\zeta_2$，两项平方和给同一结果。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 系数是 $a^m b^n$（$m,n\ge0$），所以
$$
\|f\|_{H^2}^2=\left(\sum_{m\ge0}|a|^{2m}\right)
              \left(\sum_{n\ge0}|b|^{2n}\right)
=\frac1{(1-|a|^2)(1-|b|^2)}
$$
在两参数绝对值都小于一时成立。若 $|a|=1$，但 $|z_1|<1$，仍有 $|az_1|<1$，所以该因子没有盘内极点。可是系数在 $n=0$ 的一列的绝对值全是一，使其平方不可和，故不在 $H^2$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** $f(0)=0$ 就是常数系数为零。在这个闭子空间中，$f(w)=\langle f,S_w-1\rangle$，因为从原核 $S_w$ 去掉常数项不会改变与 $f$ 的内积。这里 $S_w(w)=(3/4)^{-1}(8/9)^{-1}=3/2$，故
$$
\|S_w-1\|^2=S_w(w)-1=1/2 .
$$
Cauchy–Schwarz 得所求最大值为 $1/\sqrt2$。取 $f=\sqrt2(S_w-1)$，其范数是一、常数项为零，并在 $w$ 给出 $\sqrt2(3/2-1)=1/\sqrt2$，所以达到界。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** $\zeta_1^{-1}$ 与 $\zeta_1\zeta_2^{-1}$ 分别含负的一号和二号指数；对任一非负多重指标环面单项式作内积，至少在那个坐标留下非零指数，积分为零。这两项因指数向量不同彼此也正交，各自范数是一。剩余 $1+3\zeta_1^2$ 已在闭子空间中，故由平方范数的正交分解，它是唯一最佳近似，平方误差为二。对应全纯函数是 $1+3z_1^2$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 在归一化多圆盘面积下，单项式彼此正交，平方范数权重为 $\prod_j(\alpha_j+1)^{-1}\le1$。对 Taylor 部分和先积分，再按系数求和，得到 $\|f\|_{A^2}^2\le\|f\|_{H^2}^2$；对于一般全纯函数，等式中的面积权重也可由逐个内圆盘相位积分再把半径推到一得到，允许和为无穷。题给函数在域内局部绝对收敛，而
$$
\|f\|_{H^2}^2=\sum_{n\ge1}\frac1n=\infty,\qquad
\|f\|_{A^2}^2=\sum_{n\ge1}\frac1{n(n+1)}=1 .
$$
最后一式将通项拆为 $1/n-1/(n+1)$ 后相消。因此包含是严格的。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** $d=3,\alpha=(1,2,1),|\alpha|=4$，所以 $m_\alpha=(2!)(1!2!1!)/6!=1/180$。体积归一化的 Bergman 权重为 $3m_\alpha/(3+4)=1/420$。逐个乘坐标后，公式 (17.3) 给三个平方范数比例 $2/7,3/7,2/7$。它们的和为一，与球面上三坐标模平方之和为一相符。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 若 $a_j$ 是 $z_j$ 的系数，则 $\partial_j f(0)=a_j$，而球的范数包含一项 $\sum_j|a_j|^2/d$，其他幂的贡献非负。故
$$
\left|\sum_j b_j a_j\right|
\le\left(d\sum_j|b_j|^2\right)^{1/2}\|f\|_{H^2}.
$$
记 $\|b\|=(\sum_j|b_j|^2)^{1/2}$；当 $b\ne0$ 时，$f(z)=\sqrt d\sum_j\bar b_jz_j/\|b\|$ 范数为一且给出 $\sqrt d\,\|b\|$，故这是准确范数。若 $b=0$，泛函为零。多圆盘的每个 $z_j$ 权重都是一，同一证明给范数 $\|b\|$，把该极值函数里的 $\sqrt d$ 改为一即可。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 对任意多重指标，(17.3) 的比例 $(\alpha_j+1)/(d+|\alpha|)$ 不超过一，各单项式经坐标乘法后仍互相正交，所以对任意函数的算子范数至多一。取 $\alpha=n e_j$（$e_j$ 为第 $j$ 个坐标指标），比例 $(n+1)/(d+n)\to1$，故范数正好一。取常数时比例只有 $1/d<1$，所以不是等距映射。再取另一个坐标 $\ell\ne j$ 的 $\alpha=n e_\ell$，比例变成 $1/(d+n)\to0$，故不可能给所有函数一个正的统一范数下界比例。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 系数只在 $\alpha=(n,0,\ldots,0)$ 非零且等于一。若 $d=1$，Hardy 权重恒为一，Bergman 权重为 $1/(n+1)$，所以两种范数平方都发散。对 $d\ge2$，给定积分式与 (17.1) 给
$$
m_{n e_1}=(d-1)\int_0^1 t^n(1-t)^{d-2}\,dt .
$$
和与非负积分可交换。使用 $\sum_{n\ge0} t^n=(1-t)^{-1}$，得到 Hardy 范数平方 $(d-1)\int_0^1(1-t)^{d-3}\,dt$：$d=2$ 发散，$d\ge3$ 等于 $(d-1)/(d-2)$。Bergman 权重为
$$
\frac{d\,n!(d-1)!}{(n+d)!}
=d\int_0^1 t^n(1-t)^{d-1}\,dt .
$$
同样交换求和和积分得到 $d\int_0^1(1-t)^{d-2}\,dt$，在 $d\ge2$ 有限且等于 $d/(d-1)$。这些计算使用的是球内的体积概率测度，不额外带面积常数。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 路径上 $\|w\|^2=r^2$，每个坐标的模平方是 $r^2/d$。因此球的 Hardy 取值范数平方是 $(1-r^2)^{-d}$，在 $r\uparrow1$ 时发散；多圆盘的相应读数是 $(1-r^2/d)^{-d}$，趋于有限的 $(1-1/d)^{-d}$。路径终点虽到达球面，对 $d>1$ 仍在多圆盘内部。更重要的是，两个取值泛函是对不同 Hardy 单位球取上确界：一个用球面测度，另一个用环面测度。域的包含并不意味着这两个单位球相同，所以两个结果不矛盾。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解 18.1。** 对任意 $z,w$ 与 $0<t<1$，全纯圆盘 $g(\zeta)=z+\frac{\zeta}{t}(w-z)$ 将 $0,t$ 分别送到 $z,w$。其像无需落在某个固定有界域，因为目标是 $\mathbb C^n$。于是 $0\le k_{\mathbb C^n}(z,w)\le\rho(0,t)=\operatorname{artanh}t$，令 $t\downarrow0$ 得零。由 $0\le c\le k$，$c_{\mathbb C^n}$ 也恒为零。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解 18.2。** 记 $s=\sqrt{1-r^2}$。因为 $\langle b,a\rangle=0$，有 $\Phi_a(b)=(r,-sr)$，其范数为 $\eta=r\sqrt{2-r^2}$，满足 $\eta<1$（因 $1-\eta^2=(1-r^2)^2>0$）。所以 $k_{\mathbb B^2}(a,b)=\operatorname{artanh}\eta$。取单位向量 $e=(r,-sr)/\eta$，圆盘 $\zeta\mapsto\Phi_a(\zeta e)$ 在 $0,\eta$ 分别到达 $a,b$；这段的长恰是所求距离。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解 18.3。** 标量函数 $\langle g(\zeta),e\rangle$ 由 Cauchy–Schwarz 取值在圆盘，固定零并把 $r$ 送到 $r$，故 Schwarz 引理的取等情形迫使它等于 $\zeta$。令 $h(\zeta)=g(\zeta)-\zeta e$，则正交性给 $\|h(\zeta)\|_2^2\le 1-|\zeta|^2$。对任一固定圆盘内点和充分大的 $R<1$，每个分量在 $|\zeta|=R$ 上的模不超过 $\sqrt{1-R^2}$，最大模原理把这个界推到圆内。令 $R\uparrow1$ 得各分量皆零，故 $g(\zeta)=\zeta e$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解 18.4。** 定义 $P(z)=\langle\Phi_a(z),e\rangle$。它是球到圆盘的全纯映射，且 $P(j(\zeta))=\langle\zeta e,e\rangle=\zeta$，因为 $\Phi_a$ 为对合。对任意 $\alpha,\beta$，$j$ 的收缩给 $k_{\mathbb B^n}(j(\alpha),j(\beta))\le\rho(\alpha,\beta)$；用 $P$ 的收缩及左逆等式得反向不等式，所以为等距。因球上两种距离相同，对 Carathéodory 距离结论也成立。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解 18.5。** 将 $0,z$ 放入 $F$ 的收缩不等式，得 $\operatorname{artanh}\|F(z)\|_2\le\operatorname{artanh}\|z\|_2$，故模长收缩。例 $F(z_1,z_2)=(z_1,z_2^2)$ 非线性，但 $\|F(z)\|_2^2=|z_1|^2+|z_2|^4\le\|z\|_2^2<1$，在 $z_2=0$ 时处处取等。沿一条直线取等不迫使球到自身的映射处处线性。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解 19.1。** 同一个点 $(t,t)$ 的欧氏范数是 $\sqrt2\,t$、最大范数是 $t$，所以两域中的距离依次为 $\operatorname{artanh}(\sqrt2\,t)$ 与 $\operatorname{artanh}t$。前者严格较大。全纯包含映射的方向是 $\mathbb B^2\hookrightarrow\mathbb D^2$，故应当从球的较大读数缩到多圆盘的较小读数，所得恰与收缩方向一致。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解 19.2。** 在球中，$e_1$ 平行于 $a$，而 $e_2$ 正交，式（19.2）给出 $1/(1-r^2)$ 与 $1/\sqrt{1-r^2}$。在多圆盘中，两个数则是 $1/(1-r^2)$ 与 $1$。若有比例，第一对强制比例为一；但第二对因 $r\ne0$ 而不等。所以在同一坐标下不是常数倍。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解 19.3。** 可取 $g_1(\zeta)=(\zeta,\zeta/4)$ 与 $g_2(\zeta)=(\zeta,\zeta^2/2)$。二者均取值多圆盘，满足给定的两个端点，又显然不同。第一坐标投影是二者的左逆，故各自的距离收缩和第一投影的收缩合起来迫使所有点对等距。单位球中，若 $g(0)=0$ 且 $g(r)=r e$（$r=\|g(r)\|_2>0$），在相同归一化下练习 18.3 却强制 $g(\zeta)=\zeta e$。多圆盘的第二坐标可独立变化，球的欧氏平方和则会在圆周上把剩余分量压到零。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解 19.4。** 迭代 $N$ 次得到 $(z_1,z_2+Nc z_1^2)$，因为第一分量从不改变。若整个映射将多圆盘送入自身，则所有迭代均应如此。取任一固定 $0<|z_1|<1$、$z_2=0$，第二分量的模随 $N$ 无界，矛盾。这正是引理 19.3 的首个非线性项累计机制在本例的精确形式；一般情形不能固定其他分量不动，故改用同次系数的 Cauchy 上界。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解 19.5。** $T=DH(0)$ 是复线性等距，故单射；定义域与值域同维，所以满射。由定理 19.4 证明中的对偶极点论证，$T$ 只有逐坐标相位与置换，因而 $T^{-1}$ 也把多圆盘送到它自身。$T^{-1}\circ H$ 是全纯自映射，固定零且导数为 $I$。Cartan 唯一性没有要求这个复合预先满射，因此它必是恒等，得 $H=T$ 并顺带推出满射。

</div>

## 第二十章

[返回章末习题](20_global_laurent_series_and_logarithmic_convex_extension.md#习题)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解 20.1。** 若两点 $x,y$ 的和有限，记 $A_\alpha=|c_\alpha|e^{\langle\alpha,x\rangle}$、$B_\alpha=|c_\alpha|e^{\langle\alpha,y\rangle}$。在 $(1-t)x+ty$ 的每项为 $A_\alpha^{1-t}B_\alpha^t$。当 $0<t<1$，Hölder 不等式给
$$
\sum_\alpha A_\alpha^{1-t}B_\alpha^t
\le\Big(\sum_\alpha A_\alpha\Big)^{1-t}\Big(\sum_\alpha B_\alpha\Big)^t<\infty .
$$
端点已假定有限，故该集合凸。若在二变量中仅取 $c_{(k,k)}=2^{-k}/k^2$、$k\ge1$，则和在 $x+y\le\log2$ 时有限，超过直线后通项不再趋零。确实可包含一整条边界，因而未必开。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解 20.2。** 把第二对数坐标除以 $2$，恰得到例中的两臂，所以凸包为 $x<1$、$y<2$、$2x+y<2$。最后一个不等式等价于 $|z_1^2z_2|<e^2$。函数
$$
f(z_1,z_2)=\frac1{1-e^{-2}z_1^2z_2}
$$
在凸包内全纯。对数边界点 $(1/2,1)$ 对应正半径点 $(e^{1/2},e)$。固定第一坐标，从第二坐标的较小实值趋近这个点，分母趋零而分子不变，所以不能在那里全纯延拓。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解 20.3。** 记 $w=z_1z_2$。在 $|w|<1$，
$$
(1-w)^{-1}=\sum_{k\ge0}w^k=\sum_{k\ge0}z_1^kz_2^k .
$$
故只有 $(k,k)$、$k\ge0$ 的系数为 $1$。在 $|w|>1$，
$$
(1-w)^{-1}=-w^{-1}(1-w^{-1})^{-1}=-\sum_{k\ge1}z_1^{-k}z_2^{-k}.
$$
故只有 $(-k,-k)$、$k\ge1$ 的系数为 $-1$。给半径取对数，两个允许区域位于 $x+y=0$ 的两侧，中间没有共同开盒可将 Laurent 系数粘在同一个连通域内。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解 20.4。** 对指数 $(-2,3)$ 应选角 $(-1,2)$，式 (20.1) 给 $|c_{(-2,3)}|\le A e^{-8}$。一般指数 $(u,v)$ 选第一坐标与 $u$ 同号、第二坐标与 $v$ 同号的角，得 $|c_{(u,v)}|\le A e^{-|u|-2|v|}$。在题给小盒中，单项式的模至多 $e^{|u|/2+|v|}$，所以统一总和上界为
$$
A\sum_{u,v\in\mathbb Z} e^{-|u|/2-|v|}
=A\frac{1+e^{-1/2}}{1-e^{-1/2}}\,\frac{1+e^{-1}}{1-e^{-1}} .
$$

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解 20.5。** 在 $z=1$，绝对值和是收敛的 $\sum 1/k^2$。在 $0<r<1$ 可逐项求导，
$$
F'(r)=\sum_{k\ge1} r^{k-1}/k .
$$
任取有限项和，它随 $r\uparrow1$ 趋到对应调和部分和；这些部分和无上界且所有项非负，所以 $F'(r)$ 趋正无穷。若 $F$ 延拓全纯，导数在 $1$ 附近连续并局部有界，矛盾。单位圆盘去掉零点的对数区域 $x<0$ 已凸，绝对收敛边界点 $x=0$ 不在开凸包内，故定理未许诺延拓到那里。

</div>

## 第二十一章

[返回章末习题](21_reinhardt_holomorphic_hulls_and_boundary_obstructions.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解 21.1。** 由定理 21.2，凸包是 $0\le x\le1,\ y=2x$ 的整条对数线段上所有相位的并。单项式 $z_2/z_1^2$ 在 $K$ 上模为 $1$，故凸包上 $y-2x\le0$；其逆 $z_1^2/z_2$ 同样给 $2x-y\le0$。用 $z_1$ 与 $z_1^{-1}$ 又可从两侧限制 $0\le x\le1$，而环面最大模的对数凸性已保证所有中间环面确实填入。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解 21.2。** 三个对数点的实凸包是闭三角形 $x\ge0,\ y\ge0,\ x+2y\le2$，其整个相位逆像就是全纯凸包。单项式 $z_1z_2^2$ 在任一环面上的模为 $e^{x+2y}$，在 $K$ 上最大为 $e^2$。题给点的指数为 $1+2(3/4)=5/2>2$，故所有对应相位都被这个单项式排除。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解 21.3。** 取 $m_k=(-\lfloor\sqrt2\,k^2\rfloor,k^2)$，定义
$$
F(z_1,z_2)=\sum_{k\ge1}z_1^{-\lfloor\sqrt2\,k^2\rfloor}z_2^{k^2}.
$$
各项的模的对数是 $k^2(y-\sqrt2 x)+(\sqrt2 k^2-\lfloor\sqrt2 k^2\rfloor)x$。在域内任一紧集上，第一项至多 $-\delta k^2$，第二项绝对值至多 $\sup|x|$，所以级数正规收敛。在题给路径上，各项是 $e^{-tk^2}$，均正，且对每个固定 $k$ 趋于 $1$。任意长的有限部分和提供发散下界，故 $F$ 不能延拓过 $q$。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解 21.4。** 在 $(\mathbb C^*)^2$ 中，正一次幂 $z_j$ 强制 $|z_j|\le r_j$，负一次幂 $z_j^{-1}$ 强制 $|z_j|\ge r_j$，故凸包恰是 $K$。在 $\mathbb C^2$，负幂已不是允许测试。坐标函数只把凸包限制在闭多圆盘 $|z_j|\le r_j$；对任一整函数逐坐标用最大模原理，先把一维的内点推到边界，再把另一维推到边界，得闭多圆盘内的值均不超过在 $K$ 上的最大模。故 $\mathbb C^2$ 中凸包是整个闭多圆盘。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解 21.5。** 写 $\omega=q_1q_2$，取 $F_q(z)=1/(1-z_1z_2/\omega)$。因为域内 $|z_1z_2/\omega|<1$，分母不为零；在路径 $(r q_1,q_2)$ 上，$r\uparrow1$ 时值为 $1/(1-r)$，故不能延拓过 $q$。同一边界上的点 $(-q_1,q_2)$ 使分母成为 $2$，因此原分式在此点邻域已全纯。逐点障碍依赖边界点的相位，不能用这个单个几何级数挡住整条边界；推论 21.4 用可数个稠密条件另造一个函数才做到这一点。

</div>


## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解。** 令 $w=\zeta-z$。在一维，$W_z=(\partial_x+i\partial_y)/w$，故
$$
\frac1{2\pi}\iota_{W_z}(dx\wedge dy)
=\frac{dy-i\,dx}{2\pi w}
=\frac{d\zeta}{2\pi i(\zeta-z)}.
$$
又 $W_z(f)=2\partial_{\bar\zeta}f/(\zeta-z)$，所以式（22.3）中被减去的体积项为 $\pi^{-1}\int_\Omega \partial_{\bar\zeta}f(\zeta)(\zeta-z)^{-1}\,dx\,dy$。这给出边界 Cauchy 项减去体积 Cauchy–Green 项。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解。** 在边界 $f=1$，且 $\beta_0=d\sigma_S$，故边界项等于一。因为 $\partial_{\bar\zeta_j}f=\zeta_j$，分子 $\sum_j\bar\zeta_j\zeta_j=|\zeta|^2$。体积项用极坐标化为
$$
\frac{2}{\omega_{2d-1}}\int_{\mathbb B^d}|\zeta|^{2-2d}\,dV
=2\int_0^1 r^{2-2d}r^{2d-1}\,dr=1 .
$$
两者相减为零，恰为 $f(0)$。若误加体积项就会得到二而不是零。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解。** 当核的内部点选在球心 $a$，径向部分在 $\partial B(a,R)$ 上的外流密度为 $R^{1-2d}$，旋转部分切向不贡献。所以式（22.3）在全纯情形成为
$$
f(a)=\frac1{\omega_{2d-1}R^{2d-1}}\int_{\partial B(a,R)}f(\zeta)\,dS(\zeta).
$$
若 $f(a+w)=Q(w)$，$Q$ 是次数 $m>0$ 的全纯齐次多项式，则旋转 $w\mapsto e^{it}w$ 保持球面测度，且把 $Q(w)$ 乘以 $e^{imt}$。选择一个使因子不等于一的角度，积分只能为零。这也等于 $Q(0)$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解。** 全纯部分 $\zeta_2$ 由式（22.3）精确重现为 $z_2$。对共轭部分，由命题 22.3 得 $2M(\bar\zeta_1)(z)=2(d-1)\bar z_1/d+O(|z|^2)$。所以合起来自身无常数项，一阶项为 $z_2+2(d-1)\bar z_1/d$，不是复线性的。一方面 $S$ 核重现全纯单项式，另一方面 $\bar\zeta_1$ 与全纯单项式闭张成正交，因此 Szegő 投影只保留 $z_2$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解。** 对一个半径 $s$ 的球面，用它自己的外法向：若 $|z|<s$，去掉以 $z$ 为中心的小球后应用引理 22.1 与 Stokes，球面通量为一；若 $|z|>s$，核在整球上闭且无奇点，故通量为零。环域的边界积分等于外球通量减去内球通量。若 $|z|<r$，结果是 $1-1=0$；若 $r<|z|<R$，结果是 $1-0=1$。在内球面上，环域的外法向指向空洞，即小球自身外法向的反向。若错把内球面的通量加上，第一种情形会给出二，与核在整环域闭合矛盾。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解。** 在单位圆，$1-z\bar\zeta=(\zeta-z)\bar\zeta$，模为 $|\zeta-z|$，故 $P_S(z,\zeta)=(1-|z|^2)/|\zeta-z|^2$。这里面积测度已概率归一化，所以刚好是圆盘实 Poisson 密度的概率测度版本。命题 23.1 直接给全纯的 $\zeta^m$ 延拓为 $z^m$，共轭项延拓为 $\bar z^m$；$m=0$ 两者都为常数一。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解。** 当 $a=r e_1$，核对后 $d-1$ 个坐标的酉变换不变，因此各 $|\zeta_j|^2$（$j\ge2$）的期望相等。又球面上 $\sum_j|\zeta_j|^2=1$，所以
$$
\mathcal P_S(|\zeta_2|^2)(r e_1)
=\frac{1-\mathcal P_S(|\zeta_1|^2)(r e_1)}{d-1}
=\frac1d-\frac{r^2}{d+1}+O(r^4).
$$
而实调和延拓 $|z_2|^2+(1-|z|^2)/d$ 在 $r e_1$ 为 $(1-r^2)/d$。其二次系数 $-1/d$ 与所求的 $-1/(d+1)$ 不同。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解。** 命题 23.1 对每个全纯坐标给 $\mathbb E\,\zeta_j=z_j$，所以 $\mathbb E\,\zeta=z$。由于 $|\zeta|^2=1$，展开平方得到
$$
\mathbb E|\zeta-z|^2
=1-2\operatorname{Re}\langle \mathbb E\,\zeta,z\rangle+|z|^2
=1-|z|^2.
$$
对任意 $t>0$，Markov 不等式给概率不超过 $\min\{1,(1-|z|^2)/t^2\}$。这以二阶矩的形式量化了边界测量向 $z$ 附近集中的程度。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解。** 由式（23.2），$\lambda_a(e_1)=(1+r)/(1-r)$，$\lambda_a(-e_1)=(1-r)/(1+r)$。按式（23.3），两份面积 Jacobian 分别是这两个值的 $d$ 次方。第一坐标公式直接给 $\Phi_a(e_1)=-e_1$、$\Phi_a(-e_1)=e_1$。换面积的链式法则作用于 $\Phi_a\circ\Phi_a=I$，所以两个 Jacobian 的积必须为一；上面的计算确实满足。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解。** 记 $J_{\partial}\Psi$ 为球面面积 Jacobian。对任意连续 $h$，将协变性用于 $g=h\circ\Psi^{-1}$，得到 $\mathcal P_S h(a)=\mathcal P_S(h\circ\Psi^{-1})(\Psi(a))$。右侧积分令 $\eta=\Psi(\zeta)$，所以
$$
\int h(\zeta)P_S(a,\zeta)\,d\sigma_S(\zeta)
=\int h(\zeta)P_S(\Psi(a),\Psi(\zeta))J_{\partial}\Psi(\zeta)\,d\sigma_S(\zeta).
$$
两个密度都连续，若它们在某点不同，就可选择支撑在该点附近的连续非负 $h$，使两边积分严格不同。故两个密度处处相等。这里自同构由酉映射和显式 $\Phi_a$ 合成，保证其边界延拓及 Jacobian 都有定义。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 分别对 $x,y$ 分部积分，复线性组合给
$$
 \int (\partial_{\bar z}u)\bar v e^{-\phi}dV
 =-\int u\,\partial_{\bar z}(\bar v e^{-\phi})\,dV
 =\int u\,\overline{(-\partial_z v+\phi_z v)}\,e^{-\phi}dV.
$$
这里 $\partial_{\bar z}\bar v$ 是 $\partial_z v$ 的共轭，且 $\phi$ 实值；所以 $D^*=-\partial_z+\phi_z$。当 $\phi=\alpha|z|^2$，$\phi_z=\alpha\bar z$。应用乘积法则，$[D,D^*]v=\alpha D(\bar z)v=\alpha v$；因 $D=\frac12(\partial_x+i\partial_y)$，$D(\bar z)=1$，没有多余的因子二。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 这两个右端的系数都是多项式，乘 Gaussian 后都平方可积。第一个却有 $Sf=d\bar z_2\wedge d\bar z_1\ne0$，故若 $Tu=f$，就与分布意义的 $STu=0$ 矛盾。第二个的系数 $z_2$ 全纯，故解可取 $u=\bar z_1 z_2$：只对 $\bar z_1$ 的偏导给出 $z_2$，其他均为零，且此多项式也随 Gaussian 权平方可积。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 先用 $\partial_z|z|^2=\bar z$、$\partial_z|z|^4=2z\bar z^2$，再取 $\partial_{\bar z}$，得到 $A_\phi=a+4b|z|^2$。一维的 $(0,1)$ 形式已经顶阶，$Sf=0$ 自动成立。平方可积 $g$ 对应的估计为
$$
 \|u\|_\phi^2\le\int_{\mathbb C}
          \frac{|g(z)|^2}{a+4b|z|^2}
                         e^{-a|z|^2-b|z|^4}\,dV(z)
               \le a^{-1}\|g\|_\phi^2.
$$
若 $g$ 不是加权空间的零元素，则它在一个正测度集合上非零，而 $a+4b|z|^2>a$ 在除零点外成立，所以这两个上界量之间严格不等。这里比较的是估计给的上界，不声称第一个上界一定达到。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 复 Hessian 是对角矩阵 $\operatorname{diag}(\alpha_j)$，所以逆曲率积分是 $\sum_j\alpha_j^{-1}\|f_j\|_\phi^2$。取 $f=d\bar z_\ell$ 时，$u=\bar z_\ell$ 满足 $Tu=f$。一维 Gaussian 积分给
$$
 \|f_\ell\|_\phi^2=\prod_{j=1}^n\frac{\pi}{\alpha_j},
 \qquad
 \|\bar z_\ell\|_\phi^2=
        \frac1{\alpha_\ell}\prod_{j=1}^n\frac{\pi}{\alpha_j}.
$$
这里第 $\ell$ 个坐标利用 $\int |z|^2 e^{-\alpha_\ell|z|^2}dV=\pi/\alpha_\ell^2$；整项恰等于对应的上界。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 因为 $2\Re h=h+\bar h$，$h$ 全纯、$\bar h$ 反全纯，所以两者的所有混合导数 $\partial_{\bar z_k}\partial_{z_j}$ 均为零，Levi 算子不变。定义 $Uu=e^{-h}u$，其范数满足
$$
 \|Uu\|_{\phi}^{\,2}
 =\int |u|^2 |e^{-h}|^2 e^{-\phi}\,dV
 =\|u\|_{\phi+2\Re h}^{\,2}.
$$
乘 $e^h$ 是逆映射，所以是酉等距。对每个系数，乘子 $e^{-h}$ 光滑且全纯，分布乘积法则给 $\bar\partial(e^{-h}u)=e^{-h}\bar\partial u$；此式也保留弱定义域，因为相应两个加权范数由等距映射对应。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** $K_\alpha(\cdot,w)\in\mathcal F_\alpha^2$，故 $\langle P_\alpha g,K_\alpha(\cdot,w)\rangle_\phi=\langle g,K_\alpha(\cdot,w)\rangle_\phi$；左边再生为 $(P_\alpha g)(w)$。若此值为一，Cauchy–Schwarz 给 $\|g\|_\phi\ge K_\alpha(w,w)^{-1/2}$，取 $g=K_\alpha(\cdot,w)/K_\alpha(w,w)$ 正好达到；且等号迫使 $g$ 与此核向量成比例，所以这是唯一的最小范数选择。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** $z^m\bar z^k$ 与 $z^\ell$ 的内积由角积分判为零，除非 $m=k+\ell$。若 $m<k$，所有非负 $\ell$ 的系数都是零，所以投影为零。若 $m\ge k$，只有 $\ell=m-k$ 可出现，且
$$
 \frac{\langle z^m\bar z^k,z^{m-k}\rangle_\phi}
      {\|z^{m-k}\|_\phi^2}
  =\frac{\pi m!\alpha^{-m-1}}{\pi(m-k)!\alpha^{-(m-k)-1}}
  =\frac{m!}{(m-k)!\alpha^k}.
$$
所以投影是此系数乘 $z^{m-k}$。当 $k=0$ 恢复原全纯多项式。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 由 (25.2)，$u(z)=a(z\bar z-\alpha^{-1})+b\bar z$。整函数系数中的常项和一次项正交，故
$$
 \|u\|_\phi^2=\alpha^{-1}\|az+b\|_\phi^2
             =\pi\left(\frac{|a|^2}{\alpha^3}+\frac{|b|^2}{\alpha^2}\right).
$$
$az\bar z$ 的 Fock 投影只有零次项 $a/\alpha$，减去它不改变 $\bar\partial$。但整个 $az\bar z$ 的 $\bar\partial$ 是 $az\,d\bar z$，删整个项会改变真实右端，不能这么做。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 先对整多项式取
$$
 u=\sum_j\left(\bar z_j p_j-\alpha_j^{-1}\partial_{z_j}p_j\right),
 \qquad
 q=\sum_j\alpha_j^{-1}p_j\,d\bar z_j.
$$
此时 $Tu=f$、$u=T^*q$，故 $u$ 正交于 $\ker T$。由 $\|u\|_\phi^2=\langle u,T^*q\rangle_\phi=\langle f,q\rangle_\phi$，得到精确范数 $\sum_j\alpha_j^{-1}\|p_j\|_\phi^2$。一般整函数系数可先以各坐标的伸缩 $z_j\mapsto\sqrt{\alpha_j}z_j$ 将权重化成标准 Gaussian，故仍可用多项式作平方范数逼近。对逼近差用刚得的范数等式，解在平方空间中收敛；闭性给原方程，正交性给最小范数。伸缩后的点值估计又给紧集上一致收敛及导数一致收敛，所以写下的点态和仍有意义。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 被积指数可以写成
$$
       -\alpha|z|^2+2\Re\Bigl(\sum_j\xi_j z_j\Bigr)
       =-\alpha\left|z-\frac{\bar\xi}{\alpha}\right|^2
                                  +\frac{|\xi|^2}{\alpha}.
$$
因此平移积分给 $\|p\|_\phi^2=(\pi/\alpha)^n e^{|\xi|^2/\alpha}$。因为 $\partial_{z_\ell}p=\xi_\ell p$，(25.2) 给
$$
 u(z)=\left(\bar z_\ell-\frac{\xi_\ell}{\alpha}\right)p(z),\qquad
 \|u\|_\phi^2=\alpha^{-1}(\pi/\alpha)^n e^{|\xi|^2/\alpha}.
$$
直接看配方后的 Gaussian，括号中的平方正是第 $\ell$ 个坐标相对其中心的平方距离，平均值是 $1/\alpha$，也核对了这个范数因子。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

取任意 $\lambda>0$，令 $\phi(z)=\lambda |z|^2$。由于指数衰减强于有限次幂增长，
$$
 \int_{\mathbb C^n}|a|^2 e^{-\lambda |z|^2}\,dV
 \le C^2\int_{\mathbb C^n}(1+|z|)^{2m}e^{-\lambda |z|^2}\,dV<\infty.
$$
最后一项可沿实 $2n$ 维的球坐标检验：径向积分只多出 $r^{2n-1}$，仍被 Gaussian 支配。Levi 矩阵为 $\lambda I$，所以估计中的右端至多是 $\lambda^{-1}$ 乘上述积分，可直接求解。任意增长输入时不能保证这个积分有限，命题 26.1 因而需要逐壳选择权的大小；局部光滑化本身不变。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

取 $h_0=(e^{z_2}-1)/z_1^3$、$h_1=z_1^2z_2$，两项在各自的图上全纯，直接相减得要求的差值。所有解为 $h_0+G|_{U_0}$、$h_1+G|_{U_1}$，其中 $G$ 为任意整函数。因为差值相减为零，任意另一解与这一显式解的差能全纯粘成 $G$。不必令含负幂的一项越过 $z_1=0$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

两组解相减后在所有重叠处一致，定义全空间整函数 $G$。如 $G$ 在某个非空开图上恒为零，由恒等原理和全空间连通性，$G$ 处处为零。若只在一点 $a$ 为零，可以给每张图加上同一个 $G(z)=z_1-a_1$；这样不改差值也不改该点，却在其它点改变解。所以一点相等不够。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

把等式乘上 $z_1^{p-1}z_2^{q-1}$ 再在乘积圆周上积分。这两个额外幂均非负，故先积分 $h_1$ 的第二变量或 $h_2$ 的第一变量时，仍在相应圆盘上全纯，积分都是零。右边变成 $1/(z_1z_2)$，归一化积分为一，矛盾。原来未加权的积分只读 $z_1^{-1}z_2^{-1}$ 的系数；只要 $p$ 或 $q$ 不等于一，它本身读不到题给的单项式，需要挪动读取位置。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

取一族小多圆盘 $U_i$ 覆盖 $D$，每张图都可用局部正合性为 $a$ 找一个光滑解 $v_i$。在重叠处 $f_{ij}=v_i-v_j$ 满足 $\bar\partial f_{ij}=0$，因此全纯；在三重交集上的加法关系由差的代数消去成立。按题设取全纯 $h_i$ 使 $h_i-h_j=f_{ij}$。这时 $v_i-h_i$ 在各重叠上一致，故粘成全局光滑 $u$，且 $\bar\partial u=a$。所以两种全局问题的联系不只是从有解的方程推出可拼接，反向也成立。

</div>

[返回第二十六章习题](26_global_smooth_dbar_and_additive_cousin_gluing.md#习题)

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

在 $U_0$ 取 $h_0=z_1^m$，在 $U_1$ 取 $h_1=1$。即使 $m<0$，$U_0$ 已经去掉 $z_1=0$，所以 $h_0$ 仍全纯且不零。若在重叠处有 $z_1^m=e^A$，沿固定其它坐标的圆周应有
$$
 0=\oint dA=\oint m\,\frac{dz_1}{z_1}=2\pi i\,m,
$$
与 $m\ne0$ 矛盾。解的存在与单个过渡函数能否取对数，是这里两个不同的问题。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

因为 $g$ 处处非零，$d(dg/g)=-g^{-2}dg\wedge dg=0$，故对 (27.3) 取外微分给 $d\omega_i=d\omega_j$。从定义又得到
$$
 d\omega_i=-\sum_\nu d\rho_\nu\wedge\frac{dg_{i,i(\nu)}}{g_{i,i(\nu)}} .
$$
例如在一维用 $g_{01}=z$，选 $\rho_1=\rho_1(r)$，使它在原点附近为一、接近单位圆前为零。令 $\rho_0=1-\rho_1$。则过渡环带上 $\omega_0=-\rho_1\,dz/z$，所以 $d\omega_0=-i\rho'_1(r)\,dr\wedge d\theta$，可非零。沿某条固定径向线段搬运只解一维初值问题，指数积分公式始终适用；不需要不同路径产生同一结果。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

局部方程满足恒等式 $F_0=e^{z_1}F_1$，所以可取 $g_{01}=e^{z_1}$，并用 $h_0=e^{z_1},h_1=1$ 解拼接（反向过渡是 $e^{-z_1}$）。于是 $F=F_0/e^{z_1}=F_1=z_1^2z_2$。即使在 $z_1=0$ 或 $z_2=0$，分母也是处处非零的 $h_i$，没有除零；过渡函数由给定的全纯恒等式确定，不必在零点上先用 $F_0/F_1$ 作定义。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

写 $dH/H=\sum_j a_j(z)dz_j$。它全纯且闭，故 $\partial_k a_j=\partial_j a_k$。取 $C$ 使 $e^C=H(0)$，令
$$
 A(z)=C+\int_0^1\sum_j z_j a_j(tz)\,dt .
$$
参数积分在紧集上一致，且可逐变量微分；用闭性，
$$
 \partial_k A(z)=\int_0^1\left(a_k(tz)+t\sum_j z_j\partial_j a_k(tz)\right)dt
        =[t a_k(tz)]_{0}^{1}=a_k(z).
$$
所以 $d(e^{-A}H)=0$，且原点值为一；由连通性得 $H=e^A$。这条径向线段和积分都在 $\mathbb C^n$ 内；在穿孔重叠上，朝原点收缩会离开区域，闭的一形式也可能有非零圆周周期，正如 $dz_1/z_1$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

记两组非零拼接解为 $h_i,h'_i$。在重叠处 $h_i/h'_i=(g_{ij}h_j)/(g_{ij}h'_j)=h_j/h'_j$，所以这些比值粘成整且处处非零的 $H$。逐张图有
$$
 F'=\frac{F_i}{h'_i}=\frac{h_i}{h'_i}\,\frac{F_i}{h_i}=H F .
$$
这里没有除以可能为零的 $F$。由上一题 $H=e^A$，即得结论；该等式在所有零点处也成立。

</div>

[返回第二十七章习题](27_radial_transport_and_multiplicative_cousin_gluing.md#习题)

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1** 代入是芽环同态，且令 $w^3-z$ 变为零，所以在该商上良定义。任何 $w$ 的芽可视为不依赖 $z$ 的双变量芽，故满射。由除法，每个类唯一写成 $a_0(z)+a_1(z)w+a_2(z)w^2$。代入得到 $a_0(w^3)+wa_1(w^3)+w^2a_2(w^3)$；三项的幂次分别模三余 $0,1,2$。这个和若恒为零，逐项比较 Taylor 系数就给出全部 $a_j=0$，故单射。底环通过 $a(z)\mapsto a(w^3)$ 作用，三个余式基向量对应 $1,w,w^2$，秩仍为三。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2** 先模去 $w^2-z^3$。乘以 $z^kw$ 把 $a+bw$ 变成 $z^{k+3}b+z^ka\,w$，且 $a,b$ 独立。于是商由 $1,z,\ldots,z^{k+2}$ 与 $w,zw,\ldots,z^{k-1}w$ 构成一组复基，维数为 $2k+3$。若 $z=0$，第一式迫使 $w=0$；若 $z\ne0$，第二式迫使 $w=0$，却与第一式冲突。故公共零点仍只有原点。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3** 用 $w+z$ 对 $w$ 作多项式除法，
$$
 f_k=z(w+z)Q_k+z^{k+1}\bigl((-1)^k+1\bigr)
$$
对某个多项式 $Q_k$ 成立。第一项是 $f_1Q_k$，余项在 $k$ 为奇数时消失；在 $k$ 为偶数时等于 $2z^{k+1}$，且 $k\ge2$。又 $f_2-(w-z)f_1=2z^3$，所以每个偶数余项都是 $f_1,f_2$ 的组合。若 $f_2$ 是 $f_1$ 的全纯芽倍数，沿 $w=-z$ 代入应恒等于零，然而所得是 $2z^3$，矛盾。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4** $\mathfrak m_n$ 的芽按 (28.1) 写为 $\sum_j z_j a_j(z)$。模 $\mathfrak m_n^2$ 后每个 $a_j$ 可换成 $a_j(0)$，因为 $a_j(z)-a_j(0)$ 和 $z_j$ 都在 $\mathfrak m_n$ 中，故坐标类张成该商。每个两个零常项芽的乘积，其一次齐次部分为零；有限和仍如此。所以 $\sum_j c_jz_j\in\mathfrak m_n^2$ 迫使全部 $c_j=0$，这些类独立。若有 $r$ 个芽生成 $\mathfrak m_n$，模 $\mathfrak m_n^2$ 后任何系数同样只剩其常数项。这 $r$ 个类必须张成 $n$ 维空间，故 $r\ge n$。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5** 升链的并 $I$ 是理想，因为有限个来自并集的元素都落在链中某一共同项内。若 $I$ 有一组有限生成元，则有同一 $N$ 使各生成元都在 $I_N$ 中；由此 $I_N=I$，此后各项也相等。反过来，若某理想 $I$ 非有限生成，先取 $a_1\in I$ 非零；已选 $a_1,\ldots,a_j$ 后，总可取 $a_{j+1}\in I\setminus(a_1,\ldots,a_j)$。这样得到严格升链，与假设矛盾。

</div>

[返回第二十八章习题](28_noetherian_rings_of_holomorphic_germs.md#习题)

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** 利用 $w^2=-aw-b$，得 $(2w+a)\cdot 1=a+2w$，$(2w+a)\cdot w=-2b-aw$。两列组成的矩阵的行列式为 $-a^2+4b$，按 (29.1) 取负号，得到 $D=a^2-4b$。在重根处 $P_w=2w+a=0$，故重根是 $-a/2$，而 $P(-a/2)=b-a^2/4$，在 $D=0$ 时正好为零。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** 在 $z=a>0$ 处用 $j=0,\ldots,m-1$ 标记根 $a^{k/m}e^{2\pi i j/m}$。沿 $z=a e^{2\pi i t}$ 的对应连续根是 $a^{k/m}e^{2\pi i(j+kt)/m}$；给定初值后它唯一，因为两个非零连续根的比值是取值于有限集的连续函数。因此回路置换为 $j\mapsto j+k\bmod m$。记 $g=\gcd(m,k)$，回到首个标号所需的最小正步数是 $m/g$，所以共有 $g$ 个长度为 $m/g$ 的循环。一个单值全纯根沿回路必须回到自身，故 $m\mid k$；反之 $m\mid k$ 时 $z^{k/m}$ 就是所需的全纯根。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** $z=0$ 时只有 $w=0$，重数三。$z\ne0$ 时 $w=z$ 是二重根，$w=-z$ 是单根。因所有纤维都有重根，命题 29.1 给 $D\equiv0$。按点集而言，零集就是 $w=z$ 与 $w=-z$ 两张全纯图的并；两张图在穿孔的底域互不相交。原方程的 $P_w$ 在 $w=z$ 上恒为零，只说明不能对原方程在这张图上直接套简单根的隐函数定理。把重复因子去掉后，用 $(w-z)(w+z)$ 表示同一点集，它的两根在 $z\ne0$ 时都简单。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** 在基 $1,w,w^2$ 中依次乘 $3w^2+s$，用 $w^3=-sw-t$ 消去高次幂，得到矩阵
$$
 M=\begin{pmatrix}
       s&-3t&0\\
       0&-2s&-3t\\
       3&0&-2s
    \end{pmatrix},
 \qquad D=-\det M=-4s^3-27t^2.
$$
若 $\xi$ 是重根，$3\xi^2+s=0$ 给 $s=-3\xi^2$，代回原式得 $t=2\xi^3$。反之这组参数使 $P(\xi)=P_w(\xi)=0$，所以重根参数集恰是 $\xi\mapsto(-3\xi^2,2\xi^3)$ 的像在底域内的部分。$\xi=0$ 给三重根；$\xi\ne0$ 时 $P_{ww}(\xi)=6\xi\ne0$，故为二重根。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** 在基 $1,w,\ldots,w^{m-1}$ 中，乘法矩阵的各项由 $F$ 的系数和 $c_j$ 作有限次加乘得到，故迹全纯。固定 $z$，任意列出含重数的根 $\xi_1,\ldots,\xi_m$，令 $q_0=1$，$q_j=\prod_{\ell=1}^{j}(w-\xi_\ell)$。各 $q_j$ 的首项是 $w^j$，所以 $q_0,\ldots,q_{m-1}$ 的剩余类是基。$q_j\bigl(F(z,w)-F(z,\xi_{j+1})\bigr)$ 被 $q_{j+1}$ 整除，模去 $P=q_m$ 的余式也如此。次数小于 $m$ 且被 $q_{j+1}$ 整除的多项式由 $q_{j+1},\ldots,q_{m-1}$ 张成，理由是这些式子除以 $q_{j+1}$ 后为从零次到 $m-j-2$ 次的首一多项式；在 $j=m-1$ 时余式为零。因此换基后的矩阵为三角阵，对角元是 $F(z,\xi_{j+1})$。求和即为按重数相加的迹。

</div>

[返回第二十九章习题](29_finite_hypersurface_projections_and_discriminants.md#习题)

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 取正底点 $a>0$，五根可标成 $a^{2/5}e^{2\pi i j/5}$。沿底变量绕一周，根的延续把标号加二（模五），因此只有一个长五的循环。可取 $(z,w)=(t^5,t^2)$。因为在 $z\ne0$ 时方程与 $5w^4$ 无共同根，定理的判别式假设成立；由 30.3 节，这个单循环给出的首一因子不可约，正是原多项式。$z=s^N$ 后要消去这个置换必须 $5\mid N$，故最小 $N=5$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 要有共同根，必须 $w^2=w^3$，即 $w=0$ 或 $w=1$，从而 $z=0$ 或 $z=1$。限制到 $0<|z|<R<1$ 后，两因子根不相交，每个因子自身也只有单根。第一个因子的根在绕一周时交换，第二个因子的根在模三的标号中加一，故循环长度分别为二、三。要同时单值化，$N$ 必须同时是二和三的倍数，最小为六。代入 $z=s^6$ 后，五个表达式是 $\pm s^3$ 与 $e^{2\pi i j/3}s^2$（$j=0,1,2$），都在 $s=0$ 全纯。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 因式分解得 $(w-z)(w+z)^2$。每个 $z$ 都有重根，所以判别式恒等于零，定理 30.1 不适用于这个三次方程。尽管如此，两个根的表达式 $z,-z$ 已经全局单值；在非零处 $-z$ 带重数二，在原点两根合为三重根。若只保留点集，则方程可换成 $(w-z)(w+z)=0$，在穿孔圆盘上得到两张不同的单值图，均不需要换变量。三次是带重数的次数，不能把二重根再当作一个不同函数。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 两个转动后的芽相等，当且仅当它们对每个有非零系数的次数 $\nu$ 都满足 $\zeta^{(\ell-\ell')\nu}=1$。记 $g$ 为给出的最大公因数。上述条件等价于 $e/g$ 整除 $\ell-\ell'$：一方面 $g$ 整除所有相关次数；另一方面 $g$ 已由 $e$ 与有限个相关次数的整数线性组合给出（逐个取公因数，所得 $e$ 的正因子到稳定后就是 $g$）。所以相同芽的分类有 $e/g$ 类。两个不同芽的差只在原点可能有零点于足够小的圆盘内，且只有有限组需要比较，因此在共同的小穿孔圆盘上，每个 $t$ 恰有 $e/g$ 个不同值。这里 $e=6$，$g=\gcd(6,4,10)=2$；令 $v=t^2$ 得 $(z,w)=(v^3,v^2+v^5)$，$v$ 仍遍历小圆盘，且对这个新表达式最大公因数 $\gcd(3,2,5)=1$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 在选定平方根的底域小片上，$w=z\pm z^{5/2}$；两式的一次项相同，最先在 $5/2$ 次项分开。以 $z=t^2$，便有曲线参数 $(t^2,t^2+t^5)$，因为换 $t$ 为 $-t$ 就得到另一根。若 $w=g(z)$ 在原点全纯，则 $h(z)=g(z)-z$ 满足 $h(z)^2=z^5$。非零全纯芽的平方有偶数零阶，不可能等于五阶的 $z^5$；$h$ 若为零芽也不能满足方程。

</div>

[返回第三十章习题](30_convergent_puiseux_parametrization.md#习题)

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 在分式域里 $t=w/z$，因为两坐标代入后分别为 $t^3,t^2$。而 $t^2=z$，故 $t$ 满足 $X^2-z=0$。次数集合 $\{2a+3b:a,b\ge0\}$ 包含 $0$ 和每个至少为二的整数：偶数用 $2a$，奇数至少三可写成 $3+2a$。所以 $B/A$ 由 $[t]$ 作基，$t$ 不属于 $A$，并非环境全纯芽在尖点处的限制。它在归一化后的全纯芽环 $B$ 中是坐标，却不因此在原尖点处也变成同样的曲线函数。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** $5j$ 对 $j=0,1,2$ 依次为 $0,5,10$，模三分别是 $0,2,1$。所以余零无缺失，余二缺 $2$，余一缺 $1,4,7$。因而 $[t],[t^2],[t^4],[t^7]$ 为一组基，导子指数为八。$t^8=t^3t^5$、$t^9=(t^3)^3$、$t^{10}=(t^5)^2$，代表分别为 $zw,z^3,w^2$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** 若 $b\in t^cB$，与任意 $g\in B$ 相乘后仍在 $t^cB$，其各项次数均在 $S$，故 $bg\in A$。若 $c=0$，已有 $A=B$，结论即成立。若 $c>0$ 且非零 $b$ 的最小次数 $d<c$，取 $g=t^{c-1-d}\in B$。$bg$ 的最低次是 $c-1$，而这是最大缺失次数；最低次的系数仍非零，故 $bg\notin A$。所以满足条件的非零 $b$ 必须从至少 $c$ 次起步，零也属于 $t^cB$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 由 (31.1)，$\mathfrak m$ 是 $\mathfrak m_2=(z,w)$ 在 $R$ 中的像。其平方是 $\mathfrak m_2^2$ 的像；又 $w^p-z^q\in\mathfrak m_2^2$，所以取商并未再改变 $\mathfrak m_2/\mathfrak m_2^2$，维数为二，由 $z,w$ 的类给出一组基。$B$ 中的极大理想是 $(t)$，对应的商 $(t)/(t^2)$ 只有一维。这两个环的极大理想均由零常数项刻画，且是唯一极大理想（在 $A$ 中也可由商的局部性质，或从 $F(0,0)\ne0$ 给出单位看出）。因此任一复代数同构都会诱导这两个商的线性同构，维数矛盾。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 两个因子是 $w^2-z^3$ 和 $w^2+z^3$。第一条参数化为 $(t^2,t^3)$，第二条为 $(t^2,it^3)$，后者把 $w$ 换成 $w/i$ 即回到第一条。它们若相交，由相加、相减得 $w^2=z^3=0$，只有原点。代入 $(t^4,t^6)$ 只给 $w^2=z^3$；而第二条除原点外不满足该关系。商 $\mathcal O_2/(w^4-z^6)$ 中，两因子剩余类的乘积为零，各自却非零：若一因子在该商为零，就会在另一条曲线（原方程确实为零）上恒为零，而沿该曲线参数代入可得到非零的 $\pm2t^6$。所以这个商有零因子，不能视为整环。

</div>

[返回第三十一章习题](31_binomial_curves_normalization_and_conductor.md#习题)

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** $1+w$ 在原点为一，是单位。$w^2-z^3$ 由第三十一章的代入同态知其商为整环，故为素元；$w+z$ 同样为素元，因为把 $w=-z$ 代入，商是 $\mathcal O_1$。二者非单位的素元都不可约：若素元分解，它必整除一个因子，约去后另一因子为单位。将 $w=-z$ 代入 $w^2-z^3$ 得 $z^2(1-z)$，不是零芽，所以二者不相伴。原式正好是这两个不可约因子分别取重数二与一，再乘一个单位。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** 取 $\Phi([f])=f(z,a(z))$，其值良定义，因为 $a(0)=0$，并且代入令被模去的因子为零。任一一元芽可以不依赖 $w$ 地提升，故 $\Phi$ 满射。由第九章除法，模去首一次 $w-a(z)$ 的余式只依赖 $z$，代入式表明余式就是 $\Phi([f])$，故核为零。商是整环，因子于是为素元。如果二因子相伴，令 $w=a(z)$ 便得到 $a(z)-b(z)=0$，违反假设。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** $z,w$ 是不相伴的素元：模去一个坐标后得到另一个坐标的全纯芽环；把一个坐标设为零也可知两者不相伴。两个主理想交集的成员必须同时具备至少二重的 $z$ 与三重的 $w$，反之也够，因此交集为 $(z^2w^3)$。理想和为 $zw(z,w^2)$。若它由 $h$ 生成，则 $h$ 同时整除 $z^2w,zw^3$，故 $h$ 整除 $zw$；另一方面 $h$ 属于理想和，必是 $zw$ 的倍数。于是 $h$ 相伴于 $zw$。但若 $zw\in zw(z,w^2)$，约去非零 $zw$ 得 $1=az+bw^2$，在原点矛盾。所以理想和不是主理想。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 记最低非零齐次项分别为 $f_d,g_e$。乘积在 $d+e$ 次的项正是 $f_dg_e$，非零；更低次的项不存在，故次数相加。对正消失阶作归纳，阶为一的非单位不能是两个各至少一阶的芽的乘积，因此不可约。对更高阶芽，若可约，则拆出的两个非单位都有更低但正的消失阶，分别用归纳假设即可。这个办法给出了分解存在，并没有证明不可约芽整除乘积时必整除其中一因子，因此也不单独给出分解唯一性。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** $x=0$ 时结论成立；其余情形由唯一分解把它写成互素的 $a/b$，$a,b\in\mathcal O_n$、$b\ne0$。把 $x$ 的首一方程乘 $b^d$，其中 $d$ 为方程次数，得
$$
 a^d+c_{d-1}a^{d-1}b+\cdots+c_0 b^d=0 .
$$
若有素元整除 $b$，则它必须整除 $a^d$，也就整除 $a$，矛盾。因此分母是单位，$x$ 属于 $\mathcal O_n$。尖点芽环是 $\mathcal O_2/(w^2-z^3)$，不是环境的芽环本身；它的分式域中 $t=w/z$ 满足 $t^2=z$ 却不在这个商内，故商整闭性不能由刚才结论取得。

</div>

[返回第三十二章习题](32_unique_factorization_of_holomorphic_germs.md#习题)

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 第三十二章已区分 $w^2-z^3$ 与 $w+z$；$z$ 是素元，且不相伴于它们，因为代入 $z=0$ 分别得到非零芽 $w^2$ 与 $w$。$1-w$ 是单位，故
$$
 \operatorname{div}(F)=3[w^2-z^3]-[w+z]-4[z].
$$
正部是 $3[w^2-z^3]$，负部作为有效除子是 $[w+z]+4[z]$。乘以 $z^k$ 后，$[z]$ 的系数增加到 $k-4$，因此最小用 $k=4$ 消掉这个极点；但 $[w+z]$ 上的阶始终为 $-1$，所以任何这样的乘法都不能使原分式全纯。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** 两个分子模去 $z$ 分别为 $w,-w$，都非零，因此 $v_z(F)=v_z(G_k)=-2$。二者相加，得到 $z^k/z^2=z^{k-2}$，所以 $v_z(F+G_k)=k-2>-2$。低阶分子项恰好相消；这不是不同阶相加的情形。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** $w-z,w+z$ 是不相伴的素元（分别代入 $w=z,w=-z$，商为一元芽环，且在对方图上不恒为零）。零集就是两张图的并。命题 33.1 要求消失芽被两个因子分别整除，唯一分解表明其理想为 $((w-z)(w+z))$。生成元 $w^2-z^2$ 的两个指数均为一，不满足被 $g$ 整除所需的重数二与三，正是所求成员。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** 以 $z=t$ 参数化。第一条曲线上非零 $t$ 给 $t/t=1$，可全纯延到 $t=0$；第二条曲线上给 $t/t^2=1/t$，在原点有极点。环境中的除子是 $[z]-[w]$。沿第一条曲线，两个不同的环境因子都变为 $t$，代入才会抵消；但 $w$ 在环境中不整除 $z$，所以 $F$ 在环境中不是全纯芽。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** 对 $g$ 的每个不可约因子 $\pi$，$Z(\pi)$ 包含在 $Z(g)=Z(f)$，故命题 33.1 给 $\pi\mid f$。交换 $f,g$ 得相反的包含，所以二者的不可约因子的相伴类集合相同。重数都为一时唯一分解给出相伴；单位的情形对应空集，同样成立。若撤去重数限制，$z$ 与 $z^2$ 零集相同，却因二者的 $z$ 阶不同而不相伴。命题仍能确定因子相伴类的集合，不能确定其重数。

</div>

[返回第三十三章习题](33_meromorphic_germs_and_local_divisors.md#习题)

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** 令 $u=zw$，在单位双圆盘有 $|u|<1$。用 $\sin u$ 的 Taylor 级数，
$$
 \left|\frac{\sin u}{u}\right|
 \le \sum_{j=0}^{\infty}\frac{|u|^{2j}}{(2j+1)!}
 \le \sum_{j=0}^{\infty}\frac1{(2j+1)!}<\infty .
$$
所以 $A$ 上每一点附近都满足定理 34.1 的有界要求。级数 $\sum_{j\ge0}(-1)^j(zw)^{2j}/(2j+1)!$ 在双圆盘内收敛且给出所求全纯延拓，由唯一性没有其他延拓。任意一条轴上 $zw=0$，只剩零次项，取值一。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 对任一删去点，在 $|z_1|<r$ 的邻域有 $|e^{z_1^2}|=e^{\Re(z_1^2)}\le e^{r^2}$，符合局部有界假设，尤其无需控制其他坐标。原表达式在全空间定义整函数，所以按唯一性延拓就是 $e^{z_1^2}$，在超平面上取值一。令 $z_1$ 取趋于正无穷的实数可见原函数没有全局上界，和局部判据不冲突。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** 令 $m=\lfloor s\rfloor$。$w^{m+1}f$ 满足 $|w^{m+1}f|\le C|w|^{m+1-s}$，其中指数严格为正，故它局部有界且在 $w\to0$ 时趋于零。定理给它的全纯延拓 $H$，且 $H(z,0)=0$。由首一次 Weierstrass 除法（或逐 $w$ 次数展开），$H=wG$ 且 $G$ 全纯，于是 $G$ 正是 $w^m f$ 的延拓。若 $m\ge1$，在 $|w|<1$ 取 $f=w^{-m}$，它满足给定上界，但乘任何较小的非负整数次幂仍有极点。$m=0$ 时已经不需要乘因子，没有更小的非负整数可选。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** 取 $k=1$，$gf=(w+z)e^w$ 在原点附近有界。上界给 $w-z$ 上至多一阶，$w+z$ 上至多二阶。实际约去一个 $w+z$ 后得到 $e^w/((w-z)(w+z))$。$e^w$ 为单位，两条首一次方程不相伴，因此各有恰好一阶极点。上界在 $w-z$ 上取到，在 $w+z$ 上高估一阶。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 分别延拓 $f$ 与 $1/f$ 为全纯函数 $F,G$。在稠密的补集上 $FG=1$，由连续性处处成立，故 $F$ 仍处处非零。只要求 $f$ 有界时，删去 $A=\{w=0\}$ 并取 $f=w$ 即为反例：它在补集非零且在删去点附近有界，其延拓却在 $A$ 上为零，而 $1/w$ 在那里无界。

</div>

[返回第三十四章习题](34_bounded_extension_across_analytic_sets.md#习题)

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** $P=p$ 已首一，$R=q=w$，直接算得 $P-wR=-z^3$，故可取 $a(z)=-z^3$。若 $q=0$ 则 $w=0$，而 $p=0$ 又迫使 $z=0$，所以共同零集只有原点。固定避开 $P$ 根的外圆周做积分，所有 $z\ne0$ 的竖直圆盘都不含删点，可直接用 Cauchy 公式；再由稠密性把等式传到补集其余点。全过程不需要在 $z=0$ 的层先估计 $f$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** 第一、二条共享 $z$，第一、三条共享 $w$，第二、三条共享 $z+w$。但 $q=g_2+g_3=(z+w)^2$；在 $z=0$ 与 $w=0$ 两条线上分别代入，所得 $w^2$ 与 $z^2$ 均非零芽。因此 $q$ 不被 $p=zw$ 的任一不可约因子整除，可以按定理延拓。公共零集由 $zw=0$ 给两种情况：$z=0$ 时第三式为 $w^2=0$；$w=0$ 时第二式为 $z^2=0$。所以只剩原点。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** $p=(u+w)(v+w)$，$q=w(u+v+2w)$。$p$ 的根可以是 $w=-u$ 或 $w=-v$。此时 $q$ 的值分别为 $u(u-v)$ 与 $v(v-u)$，所以有公共根当且仅当 $uv(u-v)=0$。$p$ 本身的重根只在 $u=v$ 时出现。例如 $u=0,v\ne0$ 时，虽然 $p$ 的两个根不同，$w=0$ 仍是两式的公共根。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** $A_1=Z(z)$，因为 $z^2=0$ 已迫使 $z=0$；而 $1/z$ 在补集全纯，却不能在原点延拓，否则乘 $z$ 会得到一个在整个小邻域为一、在原点又为零的函数。$A_2$ 只有原点；$z^2,w^2$ 已没有公共不可约因子，故加入 $zw$ 后仍满足定理，所有在所述补集全纯的函数可延拓。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 对补集上的全纯代表应用定理得到全纯芽 $F$。在 $g\ne0$ 且不属于 $A$ 的一个非空开集上，有 $gF=f$；这个开集非空是因为两个非零全纯芽 $g,p$ 的乘积非零，且 $A\subset Z(p)$。恒等原理给全纯芽等式 $gF=f$，故在分式域中 $H=F$。若 $H\ne0$，全纯芽的不可约因子指数均非负；若 $H=0$，它当然全纯，按第三十三章的比较约定其阶为 $+\infty$。证明给出了分式所代表的芽，而没有让分母为零时的算式直接取值。

</div>

[返回第三十五章习题](35_hartogs_extension_without_common_factors.md#习题)

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 若 $u\in K_r$，可取 $x\in K$ 使 $\|u-x\|_\infty\le r$，故 $d_D(u)\ge d_D(x)-r\ge d_D(K)-r$。反过来，$d_D$ 在紧集 $K$ 上取得最小值于某个 $x$；在不空的闭补集中能取到与 $x$ 距离最近的 $b$，因为寻找时可限在一个足够大的闭有界球内。令 $u=x+(r/d_D(K))(b-x)$，则 $u\in K_r$，且 $\|u-b\|_\infty=d_D(K)-r$。这就给出等号。若半径恰为 $d_D(K)$，这个同样构造中的 $b$ 已在那一层的闭多圆盘中，闭盘不再包含于 $D$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 记新的加厚集为 $E$。逐坐标使用半径 $r_j$ 的 Cauchy 公式，先在 $K$ 上得估计，再用凸包中的导数测试将它移到 $p$：
$$
 \left|\partial^\alpha f(p)/\alpha!\right|
 \le \|f\|_E\prod_{j=1}^n r_j^{-\alpha_j}.
$$
故在给定的小闭多圆盘上，Taylor 级数绝对值之和至多为
$$
 \|f\|_E\sum_{\alpha\in\mathbb Z_{\ge0}^n}\prod_j(s_j/r_j)^{\alpha_j}
     =\|f\|_E\prod_j(1-s_j/r_j)^{-1}.
$$
每个几何级数都收敛，因为 $s_j/r_j<1$（$s_j=0$ 时该因子就是一）。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 多项式是整函数，所以全纯凸包包含于多项式凸包。若 $p$ 在多项式凸包内，任取整函数 $f$，选一个以原点为心的多圆盘，使 $K\cup\{p\}$ 紧含在其中。$f$ 的 Taylor 多项式在这个紧集上一致收敛到 $f$，可在更大的多圆盘上做第四章的 Cauchy 估计验证。对每个近似多项式 $P_m$ 有 $|P_m(p)|\le\|P_m\|_K$；取极限得到 $|f(p)|\le\|f\|_K$，所以 $p$ 也在全纯凸包。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 记 $t=\|z\|_\infty\in(0,1)$。到去掉原点的距离为 $t$。到外部 $\{\|y\|_\infty\ge1\}$ 的距离为 $1-t$：反三角不等式给下界，把达到最大模长的一个坐标沿同一相位增加到模长一，就取到下界。因此 $d_D(z)=\min(t,1-t)$，$d_D(K)=\min(a,1-a)>0$。凸包内含 $z=(\tau,0)$，对 $0<\tau<a$ 让 $\tau\to0$ 得距离下确界零。凸包的定义只允许 $p\in D$，所以它不含原点；原点只属于它在环境中的闭包。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 对任意 $p\in\widehat K_D$，全纯凸性与定理 36.2 保证 $d_D(p)\ge d_D(K)>r$；若 $D$ 是全空间，多圆盘包含更是直接成立。因此 $\Delta(p,r)\subset D$，整个多圆盘就是式 (36.3) 中的那个分支。$\overline{\Delta(p,s)}$ 又在其中，得到所求包含。若没有全纯凸性保证距离下界，(36.3) 只给交集中含 $p$ 的分支，不能把抛到原域外的点也算作凸包内点。

</div>

[返回第三十六章习题](36_cauchy_margins_of_holomorphic_hulls.md#习题)

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** 全平面情形已知。对真子域 $D$，若 $p\in\widehat K_D$，则任意 $a\notin D$ 给出 $1/|p-a|\le\max_{z\in K}1/|z-a|$，即 $|p-a|\ge\min_{z\in K}|z-a|\ge d_D(K)>0$。对 $a$ 取下确界得到 $d_D(p)\ge d_D(K)$；凸包又由坐标函数保证有界，并在 $D$ 中相对闭，故紧。在 $\mathbb C^2\setminus\{a\}$ 中，$1/(z_1-a_1)$ 还会在未被删掉的整张超曲面上出问题，不能作为全域全纯函数。事实上第三十五章对删去单点给出延拓，也排除了在该补集上全纯且靠近删点无界的测试。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 一个方向用各因子上的函数作为只依赖一个坐标的测试函数。反过来，设 $p_i\in\widehat{K_i}_{D_i}$，任取 $f\in\mathcal O(D_1\times D_2)$。对每个 $y\in K_2$，只看第一坐标得 $|f(p_1,y)|\le\max_{x\in K_1}|f(x,y)|\le\|f\|_K$。再把 $f(p_1,\cdot)$ 作为第二坐标的测试函数，得 $|f(p_1,p_2)|\le\max_{y\in K_2}|f(p_1,y)|\le\|f\|_K$。这证明等号，不需要全纯凸性；只有进一步说所得凸包是原域内紧集时，才要检查各因子凸包的紧性。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** 统一误差上界为 $9\cdot2^{-k}$，要小于 $1/10$，等价于 $2^k>90$；$2^6=64$、$2^7=128$，故最小 $k=7$。对任意给定 $b\in\mathbb C$，改取 $f=g+(b-g(p))a^k$。因 $a(p)=1$，恰有 $f(p)=b$；而误差至多 $|b-g(p)|\|a\|_K^k$，可取任意小，若 $b=g(p)$ 更可直接用原函数。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** 写 $q(z)=(z-1)/(z+1)=1-2/(z+1)$。$z=-1$ 已被删掉；若 $q(z)\le0$ 为实数，则 $z=(1+q(z))/(1-q(z))$ 位于 $[-1,1]$，亦不在 $D$。所以所选平方根在 $D$ 上全纯。分母为零会给 $q(z)=-1$，只可能在被删去的 $z=0$。而 $\Im q(z)=2\Im z/|z+1|^2$。从上半圆盘趋近零时，$q$ 从上半平面趋近 $-1$，平方根趋近 $i$，故 $h$ 无界。从下半圆盘看，平方根虚部负，距 $i$ 大于一，所以 $|h|<1$。在 $0$ 附近可用隐函数定理另选取值为 $-i$ 的全纯平方根（对平方根变量的偏导为 $-2i$）；它和下半侧趋近 $-i$ 的原分支在局部重合。由此得到分母在零点不消失的全纯延拓。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** 取 $Q(z)=\prod_\ell(z_1-(p_\ell)_1)^{r+1}$，其中 $p_\ell$ 是固定点，空积为一。它是非零多项式，在各固定点所有至 $r$ 阶的偏导均为零。所有满足数据的全纯函数组成非空闭仿射子集：固定点的偏导值由固定小围道的 Cauchy 公式给出，是紧集拓扑的连续泛函。这个子集继承完备度量。对给定 $B,C,N,K$ 与当前函数 $g$，开集 $C\setminus\widehat K_D$ 非空，故可选 $p$ 在其中且 $Q(p)\ne0$，因为非零多项式的零集没有内点。按引理取 $a(p)=1,\ \|a\|_K<1$，改用扰动
$$
 f_k=g+(N+1+|g(p)|)\frac{Q(z)}{Q(p)}a(z)^k .
$$
它不改规定的偏导值，且同样在 $p$ 处模大于 $N$，在 $K$ 上任意小。因此 (37.1) 在这个闭仿射子集内仍开稠密。对可数个条件应用 Baire 定理，再用原证明的沿路径反证，即得结论。

</div>

[返回第三十七章习题](37_cartan_thullen_and_generic_nonextension.md#习题)

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** 38.1 节给整族圆盘的像都在 $\widehat K_D$ 中。测试函数 $f(z)=z_j$ 的凸包不等式给 $|z_j|\le\max_K|z_j|$。若 $D$ 是真子域，第三十六章定理 36.2 在全纯凸假设下给 $\inf_{p\in\widehat K_D}d_D(p)=d_D(K)$，所以每个盘上的每个点都有所述距离下界。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** 取域 $D=\Delta$，令 $\Gamma_t(\zeta)=((1+t)/2)\zeta$，$0\le t<1$。每个闭圆盘都留在 $D$，但其边缘上的正实点 $(1+t)/2$ 趋于 $1$，故不可能由一个 $D$ 内的紧集包含所有边缘。极限闭圆盘恰为 $\overline\Delta$。原理要求时间 $1$ 也有边缘在域内；若把这族连续延到 $t=1$，它违反这一要求，所以没有矛盾。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** 对 $|\zeta|=1$，
$$
 1/4\le |\Gamma_t(\zeta)|\le3/4,
$$
所以所有边缘留在去心盘内的固定闭圆环中。初始盘心 $\Gamma_0(0)=1/4$ 在 $D$，但 $\Gamma_0(-1/2)=0$ 已不在 $D$。最终 $\Gamma_1(0)=0$。去心盘全纯凸（第三十七章练习 37.1），这个反例表明初始闭圆盘必须整体在域内，而不只是盘心在内。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** 两个线性实部在任一复直线上调和，因而各满足平均等式。对于最大值，取中心实现最大值的那一项，其圆周平均不超过最大值的圆周平均，所以最大值满足次平均不等式；连续性由两项连续得到。沿给定圆盘复合，得到 $|\Re\zeta|$，它的盘心值为零，圆周平均为
$$
 \frac{r}{2\pi}\int_0^{2\pi}|\cos\theta|\,\mathrm d\theta=\frac{2r}{\pi}.
$$
因此这里次平均不等式严格，且不需要复合函数处处可微。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** 取 $a=r=1/4$，令 $\Gamma_t(\zeta)=(r\zeta,(1-t)a,0,\ldots,0)$，$0\le t\le1$。整个像的欧氏范数至多 $\sqrt{r^2+a^2}<1$，边缘处的范数又至少为 $r>0$，故边缘都留在去心球内的固定紧集。初始第二坐标 $a$ 非零，所以初始闭圆盘在域内，而 $\Gamma_1(0)=0$。若存在连续 psh 穷竭，第三十八章证明的连续性原理会排除这个出界时刻，故不存在。

</div>

[返回第三十八章习题](38_continuity_principle_for_analytic_discs.md#习题)

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 若要移到补集，至少一个坐标 $j$ 的模必须达到 $a_j$，所以 $\ell^\infty$ 移动距离至少为 $\min_j(a_j-|z_j|)$。只移动达到最小值的坐标，沿其相位到模长 $a_j$（坐标零时任选相位），就可取到这个距离。因此
$$
 d_D(z)=\min_j(a_j-|z_j|),
 \qquad -\log d_D(z)=\max_j\bigl[-\log(a_j-|z_j|)\bigr].
$$
在任一仿射圆盘上，坐标函数在中心的模不超过其边缘模长的平均值，由全纯平均公式与三角不等式得到。递增凸函数 $x\mapsto-\log(a_j-x)$ 保持这一方向，再用 Jensen 不等式，就得每一项的次平均不等式。最大值仍保持该不等式，故所示函数 psh。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** $d_D(z)=|z|$，单项 $-\log|z|$ 当 $|z|\to\infty$ 时趋于 $-\infty$，例如其零次水平集为 $|z|\ge1$，不紧。加入 $\log(1+|z|^2)$ 后，对于 $c>0$，闭次水平集恰为
$$
 \{e^{-c}\le |z|\le (e^c-1)^{1/2}\}.
$$
若下界大于上界便为空；否则它是闭有界的，且与原点距离正。对于 $c\le0$，第二项已经不可能不大于 $c$，因而次水平集为空。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 盘上任一点的 $\ell^\infty$ 模长是 $\max(a|\zeta|,b)\le a<1/2$。去心双圆盘中，到补集的距离是该模长与一减该模长的最小值（练习 36.4），于是在这里总取前者。盘心 $d_D=b$，边缘 $d_D=a$，故盘心 $-\log b$ 严格大于边缘平均 $-\log a$。$\gamma$ 是仿射圆盘，仍不满足次平均不等式，故该距离函数不是 psh。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 取 $a(\zeta)=\exp(c+A\zeta-iB\zeta^2)$，则
$$
 \log|a(e^{i\theta})|=c+A\cos\theta+B\sin(2\theta),\qquad |a(0)|=e^c .
$$
把边缘半径再乘 $e^{-s}$ 相当于将 $v$ 的常数项减去 $s$，因此 $a$ 可换为 $e^{-s}a$，盘心半径变为 $e^{c-s}$。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 对每个向量，$\|\cdot\|_\infty\le\|\cdot\|_2\le\sqrt n\,\|\cdot\|_\infty$；对所有补集中的点取距离下确界，得 $d_D\le d_2\le\sqrt n\,d_D$。所以
$$
 0\le(-\log d_D)-(-\log d_2)\le \tfrac12\log n .
$$
为证 $-\log d_2$ psh，在定理 39.1 里改令 $\ell=\log d_2\circ\gamma$，并让 $\xi$ 遍历 $\|\xi\|_2<1$ 的向量。边缘扰动的欧氏长度小于到补集的欧氏距离，连续性原理仍使整盘留在域内。于是盘心可移动整个欧氏半径 $|a(0)|$ 的开球，给出 $d_2(\gamma(0))\ge|a(0)|$，取对数与同一个均值极限即得到次平均。不使用任何“相差有界则一起 psh”的推断。

</div>

[返回第三十九章习题](39_oka_distance_lemma_and_psh_exhaustions.md#习题)

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** 记缩放后的偶核为 $\eta_\delta$。利用 $\int\lambda\eta_\delta(\lambda)\,\mathrm d\lambda=0$ 与 $|\lambda|\le\delta$，得
$$
 \max(x,y)\le M_\delta(x,y)\le\max(x,y)+\delta/2,\qquad
 M_\delta(x,y)=\max(x,y)\quad\text{若 }|x-y|\ge\delta .
$$
当 $x=y=s$ 时，$M_\delta(s,s)=s+\tfrac12\int_{\mathbb R}|\lambda|\eta_\delta(\lambda)\,\mathrm d\lambda$。这里的增量一般小于所给的统一上界 $\delta/2$，不必等于它。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** $u-v=2\Re z-1$。当 $\Re z\ge1$ 时有 $u-v\ge1$，所以精确等于 $u$；当 $\Re z\le0$ 时有 $v-u\ge1$，所以精确等于 $v$。这是由支撑约定保证的两个半平面，若核的实际支撑更小，相等区域还可能更大。$\mathcal L_u(\xi)=\mathcal L_v(\xi)=|\xi|^2$，故 (40.3) 的前两项相加正好为 $|\xi|^2$，最后一项非负。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 卷积的结果为 $\|z\|_2^2-2\Re\langle z,\mu\rangle+\int\|\xi\|_2^2\eta(\xi)\,\mathrm dV(\xi)$，其中 $\mu=\int \xi\eta(\xi)\,\mathrm dV(\xi)$，内积在第一个变量线性。最后两项的 Levi 型为零，所以结果的 Levi 型为 $\|\zeta\|_2^2$，不要求核为偶。定理中使用偶核的是 (40.1) 对实数绝对值的平滑，主要为了使一阶矩为零，从而在两个输入相差至少一时精确返回较大者，并让正则最大值不低于原最大值。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** 取 $B_j=5$ 即有 $-B_j=-5\le F_j-1$ 于 $K_j$。再取 $A_j=32$，则 $5A_j/8-B_j=15\ge j=8$，且 $15\ge 12+2$。在 $\phi=j+1$ 的拼接层，$\theta_j-F_j\ge3$；连续性保证在各拼接点附近差仍至少为一，(40.2) 让内侧的正则最大值也精确等于外侧的 $\theta_j$，所以两定义不只是在分界上连续，而是在分界附近相同。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** 递增的非空域的并是域。对任何在 $D$ 上测试连续性原理的圆盘族，初始闭圆盘与所有边缘的像合起来是 $D$ 内紧集；由于 $D_j$ 递增且覆盖 $D$，有限子覆盖给某个 $D_J$ 已包含这个紧集。$D_J$ 有连续 psh 穷竭，故按第三十八章满足连续性原理：整族圆盘留下在 $D_J$ 中，也就不出 $D$。所以 $D$ 满足连续性原理，第三十九章给它连续 psh 穷竭，定理 40.1 再把它平滑成严格 psh 穷竭。

</div>

[返回第四十章习题](40_regularized_maximum_and_smooth_exhaustions.md#习题)

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** 在原点 $\partial\rho(\xi_z,\xi_w)=\xi_w/2$，故复切向量满足 $\xi_w=0$，且其 Levi 值是 $-|\xi_z|^2$，因为实部项的混合导数为零。取 $v=(1,0),\nu=(0,2)$，全纯二次项为 $Q(z,w)=z^2$。于是 $\gamma(\zeta)=(\zeta,-2\zeta^2)$，直接代入
$$
 \rho(\gamma(\zeta))=\Re(-2\zeta^2)-|\zeta|^2+2\Re(\zeta^2)=-|\zeta|^2 .
$$
这个盘的边缘严格在域内，中心在边界。再沿 $-\nu$ 移动实量 $s>0$，右边变为 $-|\zeta|^2-2s$，就得到整个闭圆盘在域内的同族初始盘。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** 对 $l(x)=-\log(-x)$ 有 $l'(x)=-1/x$、$l''(x)=1/x^2$。复链式法则给
$$
 \mathcal L_{l\circ\rho}(\xi)
   =\frac{\mathcal L_\rho(\xi)}{-\rho}
     +\frac{|\partial\rho(\xi)|^2}{\rho^2}.
$$
若 $\rho$ 为 psh，这两项均非负，且任一项为正便是严格正。因此 $\mathcal L_\rho(\xi)>0$ 或 $\partial\rho(\xi)\ne0$ 的非零方向都有严格正读数。若两个量同时为零，这个方向上的读数也为零。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 取 $\rho=|z|^2+|w|^{2m}-1$。它的 Levi 型是 $|\xi_z|^2+m^2|w|^{2m-2}|\xi_w|^2\ge0$，故 (41.2) 给 $-\log(1-|z|^2-|w|^{2m})$ 为连续 psh 函数。它的闭次水平集满足 $|z|^2+|w|^{2m}\le1-e^{-c}<1$，有界且闭，故为域内紧集。边界上 $w=0,|z|=1$ 时，复切空间是 $\xi_z=0$。因 $m>1$，任一非零的纯 $w$ 方向在这里的 Levi 值为零；所以虽然穷竭存在，边界并不是处处强 Levi 拟凸。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** $\mathcal L_{\rho}(\xi)=\|\xi\|_2^2$，$\partial\rho(\xi)=\sum_j\bar z_j\xi_j$。故
$$
 \mathcal L_{\rho+K\rho^2}(\xi)
    =(1+2K\rho)\|\xi\|_2^2+2K\left|\sum_j\bar z_j\xi_j\right|^2 .
$$
在边界，$\rho=0$，若 $K>1$（其实 $K\ge0$ 即可），读数至少为 $\|\xi\|_2^2$。然而原点处 $\rho=-1$，修改后的值却为 $K-1>0$。这就说明同一个修正只保证在足够薄的内侧带保持负号，不能直接把负对数公式用到整个球内。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 写 $s=|z|$。径向导数为 $2s(2s^2-r^2-1)$，在 $s=r$ 与 $s=1$ 均不为零，故在这些点 $\partial\rho$ 是非零的复线性泛函 $\mathbb C\to\mathbb C$，复切空间为零空间。径向实值函数 $f(s)$ 的 Laplace 算子为 $f''(s)+f'(s)/s$。对 $f=-\log(s-r)$ 等于 $r/[s(s-r)^2]>0$；对 $f=-\log(1-s)$ 等于 $1/[s(1-s)^2]>0$。二者的最大值连续且次调和，单复变时即 psh。它在两条边界分别趋于 $+\infty$，且域有界，所以每个闭次水平集紧含于环域。这是环域虽不实凸，却有 psh 穷竭的直接证明。

</div>

[返回第四十一章习题](41_levi_boundary_tests_and_strict_psh_collars.md#习题)

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1** 对 $\rho=\|z\|_2^2-1$ 有 $\rho_{z_j}=\bar z_j$、$\rho_{j\bar k}=\delta_{jk}$，而 $|\nabla\rho|=2$ 于边界。于是所要求的切向条件就是 $\sum_j\bar z_jv_j=0$，表面项为 $\frac12\int_{\partial D}\sum_j|v_j|^2e^{-\phi}\,\mathrm dS$。给定权重的 Levi 型是 $a\|\xi\|_2^2$，故 (42.5) 可取 $c=a$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2** $\bar z_1v_1+\bar z_2v_2=\bar z_1\bar z_2-\bar z_2\bar z_1=0$。无权时 $T^*v=-\partial_{z_1}\bar z_2+\partial_{z_2}\bar z_1=0$，而 $Sv=-2\,\mathrm d\bar z_1\wedge\mathrm d\bar z_2$，故左边为 $4\operatorname{Vol}(D)$。右边的导数和来自 $D_2v_1=1,D_1v_2=-1$，为 $2\operatorname{Vol}(D)$，体积的权重曲率项为零。边界上 $|v|^2=|z_1|^2+|z_2|^2=1$，表面项为 $\tfrac12\operatorname{Area}(\partial D)=2\operatorname{Vol}(D)$，两边相等。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3** 在边界 $\rho=0$，所以 $\partial\widetilde\rho=h\,\partial\rho$，且 $|\nabla\widetilde\rho|=h|\nabla\rho|$。边界条件因 $h>0$ 而等价。将 $\partial\bar\partial(h\rho)$ 展开：带 $\rho$ 的项在边界为零，带 $\partial\rho$ 或 $\bar\partial\rho$ 的交叉项在与切向 $v$ 配对时为零。剩余 Levi 型是 $h\mathcal L_\rho(v)$；分子分母均乘同一个 $h$，所以边界积分不变。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4** 此时只有一个系数 $v_1$，而 $\rho_z=(\rho_x-i\rho_y)/2\ne0$ 于边界（因为 $\rho$ 为实值且梯度非零）。故边界条件为 $\rho_zv_1=0$，必有 $v_1=0$ 于边界。表面项的分子 $\rho_{z\bar z}|v_1|^2$ 因此恒为零，与 $\rho_{z\bar z}$ 的符号无关。几何上这是由于一复维的复切空间为零空间。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5** 权重的 Levi 型有下界 $a$，所以 $\|u\|_\phi^2\le a^{-1}\|f\|_\phi^2\le a^{-1}\|f\|_{L^2(D)}^2$。因 $e^{-aR^2}\le e^{-\phi}\le1$ 于 $D$，得所要求的未加权界。常数的对数为 $aR^2-\log a$，导数 $R^2-1/a$ 在 $a=1/R^2$ 处为零，二阶导数 $1/a^2>0$，所以这是全局最小点，对应上界常数 $eR^2$。

</div>

[返回第四十二章习题](42_weighted_dbar_identity_with_boundary.md#习题)

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1** 令 $s=\|z-p\|_2^2+\varepsilon^2$，则
$$
 \mathcal L_{\log s}(\xi)=
 \frac{s\|\xi\|_2^2-\bigl|\sum_j\overline{(z_j-p_j)}\xi_j\bigr|^2}{s^2}
 \ \ge\ \frac{\varepsilon^2\|\xi\|_2^2}{s^2}.
$$
不等式是 Cauchy–Schwarz，所以 $\varepsilon>0$ 时对任一非零方向严格正。若只取 $\varepsilon=0$ 的正则部分，沿径向的非零方向可以取到零，不能直接保留这个严格性下界。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2** 令 $P_k$ 为最低非零齐次项，在小球有 $u(p+r\theta)=r^kP_k(\theta)+O(r^{k+1})$，余项在单位方向 $\theta$ 上一致。上界 $|u|\le Cr^k$ 给出一次径向积分 $r^{2k-2\beta+2n-1}$。若 $k>\beta-n$，指数大于 $-1$，故有限。若 $k\le\beta-n$，在单位球面的某个开片上 $|P_k|$ 有正下界；缩小半径后，该片的径向开锥内 $|u|\ge c r^k$。在那里同一径向积分是下界乘一个正面积因子，指数不大于 $-1$，故发散。特别地，$\beta=n$ 时正好要 $u(p)=0$。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3** 条件是 $4e^{-m/6}<1/10$，即 $m>6\log 40$。因 $22<6\log40<23$，最小整数为 $23$。支撑估计先给的是平方范数的 $e^{-m(b-a)}$ 衰减；用平方平均转成函数值也先控制其平方，再开平方才是题面的范数，所以指数除以二。没有提高原来的平方估计，不能直接把指数加倍。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4** 在各点周围选两两不交、紧含于 $D$ 的小球，取 $\chi$ 支撑在这些球的并内、在各 $p_j$ 的小邻域恒等于 $b_j$。取 $f=\bar\partial\chi$，其紧支撑避开所有 $p_j$。权重改成
$$
       \phi_\varepsilon=\|z\|_2^2+
               n\sum_{j=1}^{\ell}\log(\|z-p_j\|_2^2+\varepsilon^2).
$$
各对数项 psh，故曲率下界仍有恒等型；右端的加权平方积分一致有界，因为支撑与每点都有正距离。照 (43.4) 的弱极限和单调收敛，得到解 $u$ 对相乘的奇权 $\prod_j\|z-p_j\|_2^{-2n}e^{-\|z\|_2^2}$ 平方可积。确切地说，固定 $\delta>0$ 时正则化权的比值上界可取 $\delta^{-2n\ell}$（$0<\delta\le1$），所以仍可在一个共同 Hilbert 空间取弱极限。在 $p_j$ 附近，其他奇权因子有正而有限的上下界，并且 $u$ 全纯；因此该处仅剩 $\|z-p_j\|_2^{-2n}$ 迫使 $u(p_j)=0$。于是 $F=\chi-u$ 全纯并取所指定的各值。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5** 将光滑严格 psh 穷竭 $\psi$ 平移为非负。记 $M_j=\int_{\{j\le\psi<j+1\}}|f|^2\,\mathrm dV$（$j\ge0$）；每个 $M_j$ 有限，因为所在壳的闭包紧。可取光滑凸递增函数 $b(t)$ 为 $t_+=\max(t,0)$ 用支撑在 $[-1/4,1/4]$ 的偶非负质量一核所作的卷积。于是 $b(t)=0$ 当 $t\le-1/4$，$b(t)=t$ 当 $t\ge1/4$。令
$$
 \lambda(t)=\sum_{j\ge0}2\bigl(\log(1+M_j)+j+1\bigr)b(t-j+1/2).
$$
和局部有限，故光滑、凸且递增（允许导数为零）。在 $t\in[j,j+1)$，第 $j$ 项已至少为 $\log(1+M_j)+j+1$。因此以 $\phi=\lambda(\psi)+\|z\|_2^2$ 加权后，$f$ 的平方积分不超过 $\sum_j e^{-j-1}$，且 $\mathcal L_\phi\ge I$。命题 43.1 给弱解。再在每个小多圆盘上用第十章的局部 $\bar\partial$ 正合性给一个光滑解，二者之差弱全纯，有全纯代表。因此原弱解在每个邻域都有光滑代表，交叠上这些代表几乎处处相等而且连续，故处处相等，拼为全局光滑解。

</div>

[返回第四十三章习题](43_localized_dbar_and_the_levi_problem.md#习题)

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1** 若 $p\notin K$，由闭凸集的最近点分离法，可取一个实线性泛函 $\ell$ 使 $\ell(p)>\max_K\ell$。取 $L(z)=\ell(z)-i\ell(iz)$ 可将它写成复线性泛函的实部，从而全纯函数 $e^L$ 的模在 $p$ 严格大于它在 $K$ 上的最大模，排除了 $p$。$K$ 本来就属于其凸包，故全纯凸包等于 $K$；又第三十六章练习 36.3 证明整函数凸包与多项式凸包相同。先用定理 44.2 取整函数逼近，再截取整函数的 Taylor 级数，便得多项式逼近。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2** 在逆时针圆周上乘以 $z^{k-1}$，积分得到
$$
 2\pi=\left|\oint_K(z^{-k}-P(z)) z^{k-1}\,\mathrm dz\right|
       \le 2\pi r^k\|z^{-k}-P\|_K .
$$
等式来自 $z^{-1}$ 的积分为 $2\pi i$，而 $z^{k-1}P(z)$ 仍是多项式，积分为零。$P=0$ 时最大误差恰为 $r^{-k}$，所以这是最优下界。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3** 若 $P_m$ 在所述乘积圆周上一致收敛，对 $P_m-P_\ell$ 逐坐标用最大模原理，闭多圆盘积上的上确界不超过圆周上的上确界。因此它们在闭盘积内也一致 Cauchy，极限连续，且在开盘积内以局部一致收敛保证全纯，其在 $K$ 的限制即原函数。反过来，设 $f$ 是闭盘积上连续、开盘积全纯的函数。对 $0<s<1$，$f_s(z)=f(sz)$ 在比原闭盘积大的开多圆盘全纯，而且 $s\uparrow1$ 时由紧集上一致连续性知 $f_s\to f$ 一致。对每个 $s$，它的 Taylor 多项式在原闭盘积上一致逼近 $f_s$。两个误差相加可任意压低，即得结论。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4** 对 $j\ne k$，取一个复线性泛函 $\ell_{jk}$ 使 $\ell_{jk}(p_j-p_k)\ne0$，例如选其中一个非零坐标。定义
$$
 L_j(z)=\prod_{k\ne j}
       \frac{\ell_{jk}(z-p_k)}{\ell_{jk}(p_j-p_k)},
 \qquad L_j(p_k)=\begin{cases}1,&k=j,\\0,&k\ne j.\end{cases}
$$
这些是多项式（空积为一）。取原定理的近似函数 $F$，改为
$$
 \widetilde F=F+\sum_{j=1}^s(f(p_j)-F(p_j))L_j .
$$
则在各 $p_j$ 取值正确，由于 $p_j\in K$，有 $\|\widetilde F-f\|_K\le(1+\sum_j\|L_j\|_K)\|F-f\|_K$。右边的固定因子有限，故仍可让误差任意小。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5** 对第三十六章所设的加厚集 $K_r$，取 $r_j\downarrow0$，且 $r_1<d_D(K)$。所有 $H_j=\widehat{K_{r_j}}_D$ 是递减的紧集；又 $\bigcap_j H_j=K$，因为每个 $g\in\mathcal O(D)$ 在共同加厚紧集 $K_{r_1}$ 上一致连续，给出 $\|g\|_{K_{r_j}}\to\|g\|_K$。于是交集里的点满足凸包测试，属于 $\widehat K_D=K$，反包含直接成立。若每个 $H_j$ 都遇到 $D\setminus U$，则由 $H_1$ 的紧性可取极限点留在全部 $H_j$ 且在 $D\setminus U$，矛盾。选一个 $H_j\subset U$；它作为凸包已经全纯凸，故可对它做 Oka–Weil 逼近。最后在每个 $p\in K$ 周围的半径 $r_j$ 的闭多圆盘都在 $K_{r_j}\subset H_j$，Cauchy 估计给
$$
 |\partial^\alpha(F-f)(p)|
     \le \alpha! r_j^{-|\alpha|}\|F-f\|_{H_j}.
$$
对有限个 $|\alpha|\le k$ 同时取极限即可。

</div>

[返回第四十四章习题](44_oka_weil_approximation_by_weighted_dbar.md#习题)

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1** 两个多圆盘都实凸，因而都是拟凸域（第六章给全纯域性质，第三十九章给 psh 穷竭）。任取非空紧 $K\subset P$。对每个坐标，$\max_K|z_j|<r_j$，而在 $Q$ 算出的凸包中测试函数 $z_j$ 把同一个上界传给凸包上的点。于是 $\widehat K_Q$ 中所有点的坐标均满足 $|z_j|<r_j$，即 $\widehat K_Q\subset P$，故包含是 Runge 的。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2** 复直线 $w=0$ 上最大模原理给 $\{(z,0):|z|\le a\}\subset\widehat K_D$。反过来用测试函数 $w$ 与 $z$，分别迫使 $w=0$ 与 $|z|\le a$，故为等号。$f(z,w)=1/z$ 在 $\Omega$ 上全纯。任取 $F\in\mathcal O(D)$，沿 $w=0$ 对半径 $a$ 的圆周积分，$F(z,0)$ 的积分为零，$1/z$ 的积分为 $2\pi i$。故 $2\pi\le2\pi a\|f-F\|_K$，误差至少为 $1/a$，且 $F=0$ 时恰达到。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3** 设 $K=\{\|z\|_2=a\}$，$0<a<1$。在球 $D$ 内通过原点的复直线上用最大模原理，得 $\{\|z\|_2\le a\}\subset\widehat K_D$。若 $p\in D,\|p\|_2>a$，测试函数 $z\mapsto \langle z,p\rangle/\|p\|_2$ 在 $p$ 的模为 $\|p\|_2$，在 $K$ 上至多为 $a$，故外点排除。Hartogs 延拓使 $\mathcal O(\Omega)$ 的每个函数来自 $\mathcal O(D)$，因此在 $p\in\Omega$ 做两种凸包的测试完全等价，得 $\widehat K_\Omega=\widehat K_D\setminus\{0\}$。在一般情况下，(45.2) 的证明只用了限制与对 $K\cup\{p\}$ 的一致逼近，因此也不需要内域全纯凸；那项假设是在把交集等式升级成完整包含时才用的。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4** 记两步包含为 $\Omega_i\subset D_i$（$i=1,2$）。内外两个积域都拟凸：可给各因子的 psh 穷竭加常数使非负，再将分别投影拉回的两个穷竭相加；其次水平集留在两个相应紧次水平集的积内。对内侧积域的紧集 $K$ 取投影 $K_i\subset\Omega_i$。按第三十七章，
$$
 \widehat K_{D_1\times D_2}\subset
                \widehat{K_1}_{D_1}\times \widehat{K_2}_{D_2}.
$$
每个因子包含具有 Runge 性质，(45.1) 使右边落入 $\Omega_1\times\Omega_2$。再用 (45.1) 的充分性即可。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5** 固定 $j_0$，$f\in\mathcal O(D_{j_0})$，紧集 $K\subset D_{j_0}$ 与 $\varepsilon>0$。对 $j\ge j_0$ 令
$$
 L_j=K\cup\{z\in D_j:\|z\|_\infty\le j,\ d_{D_j}(z)\ge 1/j\}.
$$
若 $D_j$ 为全空间，采用距离 $+\infty$ 的约定。每个 $L_j$ 紧含于 $D_j$，且因 $D_j$ 递增，这些紧集也是递增的。并集内任意紧集先落在某个 $D_J$ 内，由与补集的正距离和模有界性，最终落入某个 $L_j$。令 $f_{j_0}=f$，逐步取 $f_{j+1}\in\mathcal O(D_{j+1})$ 满足
$$
 \|f_{j+1}-f_j\|_{L_j}<\varepsilon\,2^{-(j-j_0+2)} .
$$
对并集的任意紧集，足够靠后的相邻差由这一可求和数列控制，故 $f_j$ 在该紧集一致收敛。对任意小闭圆盘积用全纯函数的局部一致极限定理，得到全并集上的全纯极限 $F$。由于 $K$ 从第一步就一直包含在 $L_j$ 中，$\|F-f\|_K\le\varepsilon/2<\varepsilon$。

</div>

[返回第四十五章习题](45_runge_pairs_and_holomorphic_hulls.md#习题)

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1** 部分分式给
$$
 \frac1{(z-a)(z-b)}
  =\frac1{a-b}\left(\frac1{z-a}-\frac1{z-b}\right).
$$
取 $h_0=(a-b)^{-1}(z-a)^{-1}$、$h_1=(a-b)^{-1}(z-b)^{-1}$，在各自的图上皆全纯，差即所给数据。全部解为 $(h_0+G|_{U_0},h_1+G|_{U_1})$，其中 $G$ 为任意整函数；因为两组解相减后在重叠上相等，能全纯粘成 $G$。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2** 在每个正整数 $j$ 的小圆盘上写 $F_j=(z-j)^{-2}+a_j(z-j)^{-1}$，可统一取圆盘半径 $1/4$，使它们两两不交；在所有正整数的补集令 $F_0=0$。两图相交时唯一可能的极点 $j$ 已在补集的定义域外，所以 $F_j-F_0$ 在重叠处全纯。这些差自动满足三重条件。$\mathbb C$ 是拟凸域，定理 46.2 的应用给全局亚纯函数，其在各小盘只比对应 $F_j$ 少了全纯项，在整数补集则全纯。任意两种实现的差在补集全纯，并在每个正整数处因主部消去而全纯，所以这个自由度正是加任意整函数。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3** 在 $U_0$ 上 $b_0=\rho_1 z^{-2}$，在 $U_1$ 上 $b_1=-\rho_0 z^{-2}$（因 $\rho_0$ 在原点邻域为零，补零无碍）。于是全局形式为 $\alpha=z^{-2}\bar\partial\rho_1$，它在原点邻域补为零。可取
$$
 u=(\rho_1-1)z^{-2}
$$
并在零点附近定义为零。该函数全局光滑且 $\bar\partial u=\alpha$。由 $h_i=b_i-u$ 得 $h_0=z^{-2},h_1=0$。这是与局部极点位置一致的一次直接拼接。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4** 不能。被删中心点的理想可用所有坐标 $z_1,\ldots,z_n$ 作为方程。当 $n\ge2$，它们无公共不可约因子；第三十五章定理给全纯延拓到中心，不要求事先有界。于是若一个局部亚纯函数在整个去心邻域全纯，中心也没有真正的孤立极点。练习 46.2 中的主部是在单复变中定义的；多复变的极点可以沿超曲面存在，却不能把这道练习逐个中心点直接复用。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5** 取实值函数 $u=\log|z|^2$，它在 $\mathbb C^*$ 上光滑且全局单值，并有 $\bar\partial u=\mathrm d\bar z/\bar z$。沿 $z=e^{it}$、$0\le t\le2\pi$，有 $\mathrm d\bar z/\bar z=-i\,\mathrm dt$，故积分为 $-2\pi i$。$\alpha$ 只是 $du$ 的 $(0,1)$ 部分；$du=\mathrm dz/z+\mathrm d\bar z/\bar z$ 的另一部分沿该圆积分为 $2\pi i$，相加为零。所以普通线积分不为零并不否定 $\bar\partial$ 方程的全局解。

</div>

[返回第四十六章习题](46_global_additive_cousin_on_pseudoconvex_domains.md#习题)

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1** 可取 $h_0=z^m,h_1=1$。即使 $m<0$，$U_0$ 也排除了零，所以 $h_0$ 处处非零且全纯。反设重叠上 $z^m=e^A$，求对数微分得 $dA=m\,dz/z$。在 $1<|z|<2$ 的圆周上积分，左边为零，右边为 $2\pi i m$，与 $m\ne0$ 矛盾；乘法拼接的成功不以原过渡函数能取全纯对数为前提。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2** 由定理 46.2 找全纯 $a_i$ 使 $a_i-a_j=c_{ij}$。对第一套坐标 $v_i$，定义第二套坐标 $\widetilde v_i=e^{a_i}v_i$。则
$$
 \widetilde v_i=e^{a_i}g_{ij}v_j
   =g_{ij}e^{a_i-a_j}\widetilde v_j
   =\widetilde g_{ij}\widetilde v_j.
$$
所以这组图内全纯线性映射满足换图要求，逆映射局部乘 $e^{-a_i}$，给出全纯同构，而不要求两线丛本身平凡。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3** 合成作用时多出的因子是 $e^{2\pi i k m s}=1$，因而仍为整数格的作用，局部全纯对数图给线丛坐标。若有非零连续截面，沿 $v=iy$ 的各闭回路形成同伦，绕数从 $u=0$ 到 $u=2\pi i$ 不变；但末端函数是初端函数乘 $e^{iky}$，绕数增加 $k$，所以必须 $k=0$。当 $k=0$ 时纤维坐标在所有平移下不变，常量截面 $1$ 即给平凡化。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4** 纤维张量积上的换标尺为两个乘子的积 $e^{k m v}e^{\ell m v}=e^{(k+\ell)mv}$，就是 $L_{k+\ell}$ 的坐标规则。若 $L_k$ 与 $L_\ell$ 连续同构，两边与 $L_{-\ell}$ 张量后给 $L_{k-\ell}\cong L_0$。右边有连续非零截面，故第三题迫使 $k-\ell=0$。这说明这一族中整数参数互不混淆，不额外断言 $D$ 上所有线丛都在这一族中。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5** 在任意全纯线丛上，用局部单位分解和过渡函数构造第二十七章 (27.2) 的光滑联络形式；它们在换标尺时满足 (27.3)，所以沿路径的搬运一致。星形假设保证从原点到 $z$ 的路径 $\gamma_z(t)=tz$ 全在 $D$。把原点同一个非零纤维向量沿这些路径搬运，局部解由一阶线性微分方程的指数积分给出，必不为零。按第二十七章的有限分段论证，端点在小邻域内变化时可固定同一组分段和图，故所得截面光滑。这一步用的是星形路径，不用拟凸性。随后定理 47.1 利用拟凸域的全局 $\bar\partial$ 解，把该光滑非零截面修正为全纯非零截面，完成平凡化。

</div>

[返回第四十七章习题](47_holomorphic_line_bundles_and_topological_obstructions.md#习题)

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1** 这是最高反全纯次数 $(0,2)$ 的形式，任何 $\bar\partial$ 再作用都落入零空间 $(0,3)$。取
$$
 u=\frac{z_2^b\bar z_1^{\,a+1}}{a+1}\,\mathrm d\bar z_2.
$$
沿 $\bar z_1$ 微分给 $f$，沿 $\bar z_2$ 微分零（即使有这一偏导，相同的一形式楔积也为零）。因此 $\bar\partial u=f$。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2** 第一项的 $\bar\partial$ 给 $\frac12\mathrm d\bar z_1\wedge\mathrm d\bar z_2$，第二项交换楔积次序后也给同样的一半。用一元 Gaussian 矩
$$
 \int_{\mathbb C}e^{-\lambda|z|^2}\,\mathrm dV=\frac{\pi}{\lambda},
 \qquad
 \int_{\mathbb C}|z|^2e^{-\lambda|z|^2}\,\mathrm dV=\frac{\pi}{\lambda^2}
$$
并按两坐标分离，有 $\|f\|_\phi^2=\pi^2/\lambda^2$、$\|u\|_\phi^2=\pi^2/(2\lambda^3)$。本题 $q=2,c=\lambda$，所以 (48.1) 恰给这个上界，所写解取到该范数。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3** 缩并对左楔乘满足 $I_j(\mathrm d\bar z_k\wedge v)=\delta_{jk}v-\mathrm d\bar z_k\wedge I_jv$：若首因子就是所删者给第一项；删后面的因子多过一张一形式，带负号；不存在相应因子时该项为零。即 $I_jE_k+E_kI_j=\delta_{jk}\mathrm{Id}$。在 $\phi=0$ 时没有低阶项，且常系数导数可交换，因此
$$
   \bar\partial^\sharp\bar\partial+\bar\partial\bar\partial^\sharp
   =-\sum_{j,k}(I_j E_k+E_k I_j)\partial_{z_j}\partial_{\bar z_k}
   =-\tfrac14\Delta\,\mathrm{Id}.
$$

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4** 差满足 $\bar\partial(u-u')=0$，类型为 $(p,q-1)$。当 $q\ge2$ 时，$q-1>0$，由本章的 Dolbeault 消失结论可找 $(p,q-2)$ 形式 $w$ 使它等于 $\bar\partial w$。当 $q=1$ 则 $u-u'$ 为全纯 $p$ 形式。举例在 $\mathbb C^2$ 取 $q=2,p=0$、$f=0$，令 $u=\bar z_1\,\mathrm d\bar z_1$、$u'=0$，则二者均为解，差的系数 $\bar z_1$ 不是全纯；它却是 $\bar z_1^2/2$ 的 $\bar\partial$。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5** 一元标量解为 $g=\bar z_1^2/2$，满足 $\bar\partial g=\bar z_1\,\mathrm d\bar z_1$。但 $\bar\partial(g\,\mathrm dz_1)=\bar z_1\,\mathrm d\bar z_1\wedge\mathrm dz_1=-f$，因为在本书的类型顺序还要把 $\mathrm dz_1$ 换到前面。所以取 $u=-g\,\mathrm dz_1$ 才得到 $\bar\partial u=f$。这就是 (48.1) 前所说明的 $(-1)^p$ 在 $p=1$ 时的出现。

</div>

[返回第四十八章习题](48_higher_dolbeault_solvability_and_regularities.md#习题)

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1** 设 $H(t,z)=tz$，把拉回分解成含 $\mathrm dt$ 与不含 $\mathrm dt$ 的部分：
$$
 H^*\omega=\mathrm dt\wedge t^{k-1}\iota_z\omega(tz)+t^k\omega(tz).
$$
这来自每个坐标微分 $\mathrm d(tz_j)=z_j\,\mathrm dt+t\,\mathrm dz_j$，取含 $\mathrm dt$ 的项恰好就是缩并。闭性 $d(H^*\omega)=0$ 的含 $\mathrm dt$ 分量给 $\partial_t(t^k\omega(tz))=d_z(t^{k-1}\iota_z\omega(tz))$。在紧集上所有系数光滑，故对 $t$ 积分可与 $d_z$ 交换；因为 $k>0$，左端两端点的差就是 $\omega(z)$。$B\omega$ 的系数全纯，例如在小闭多圆盘上可把 Cauchy 积分与 $t$ 积分交换。对所给例子，
$$
 B\omega=\int_0^1 t^2 z_1(z_1\,\mathrm dz_2-z_2\,\mathrm dz_1)\,\mathrm dt
          =\tfrac13 z_1(z_1\,\mathrm dz_2-z_2\,\mathrm dz_1).
$$
求 $d$ 可直接核对得 $z_1\,\mathrm dz_1\wedge\mathrm dz_2$。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2** 写 $f(z)=\sum_{m\in\mathbb Z}a_m z^m$。任一全纯一形式 $f(z)\,\mathrm dz$ 已经闭。去掉 $m=-1$ 的项，令
$$
 G(z)=\sum_{m\ne-1}\frac{a_m}{m+1}z^{m+1}.
$$
原 Laurent 级数在每个闭圆环正规收敛，因除数 $|m+1|\ge1$，且多乘的 $|z|$ 在各闭圆环上有界，新级数仍绝对一致收敛。逐项求导可在更小圆环上由 Cauchy 估计保证，从而 $f(z)\,\mathrm dz=a_{-1}\,\mathrm dz/z+\mathrm dG$。若 $\mathrm dz/z$ 全纯精确，沿单位圆积分应为零，实际为 $2\pi i$，故所给类非零且张成一维空间。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3** 对每一对 $i<j$，取第 $i,j$ 个坐标分别为 $e^{it},e^{is}$（按 $t,s$ 的顺序定向），其余坐标为 $1$ 的实环面。在这个环面上，$\mathrm dz_i/z_i=i\,\mathrm dt$、$\mathrm dz_j/z_j=i\,\mathrm ds$，故对应二形式积分为 $(2\pi i)^2\ne0$。另两种形式各有一项来自固定坐标，拉回即为零。若三类的线性组合精确，Stokes 定理使在三个环面上的积分都为零，分别得到三个系数为零。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4** 复维数是二，所以全纯三形式空间为零。设 $\mathrm{vol}=\mathrm dx_1\wedge\cdots\wedge\mathrm dx_4$，$V(x)=x/\|x\|_2^4$，记 $\alpha=\iota_V\mathrm{vol}$。逐坐标算得
$$
 d\alpha=(\operatorname{div} V)\,\mathrm{vol},\qquad
 \operatorname{div} V=4\|x\|_2^{-4}-4\|x\|_2^{-6}\sum_j x_j^2=0 .
$$
在向外定向的单位三维球面，$V$ 是单位外法向，$\alpha$ 的限制就是面积形式，积分正且非零。若 $\alpha=d\beta$ 在去心空间成立，拉回到闭球面后 Stokes 定理会使积分为零。因此它给一个非零三次光滑 de Rham 类。该域不是拟凸的：第三十八章的圆盘族也适用于去心全空间（其边缘仍在一个固定紧球壳内、中心最终到零），违反连续性原理。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5** 反全纯次数一的部分为 $z\,\mathrm d\bar z$，取 $\beta=|z|^2$ 有 $\bar\partial\beta=z\,\mathrm d\bar z$。减去 $d\beta$ 即剩 $\mathrm dz/z$。若另取 $\beta+G$，其中 $G$ 全纯，剩下的是 $\mathrm dz/z-dG$；二者差一个全纯精确形式，故全纯 de Rham 类不变。实际上任意两个所选的 $\bar\partial$ 原函数之差都全纯。

</div>

[返回第四十九章习题](49_holomorphic_de_rham_on_pseudoconvex_domains.md#习题)

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1** 在重叠处 $x\ne0$、$u\ne0$，有 $u=1/x$、$v=y/x$，逆式为 $x=1/u$、$y=v/u$。Jacobian 矩阵为
$$
 \begin{pmatrix}-x^{-2}&0\\-yx^{-2}&x^{-1}\end{pmatrix},
$$
故行列式 $-x^{-3}$，在重叠处处处非零。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2** 次数为 $k$ 的单项式 $Z_0^{a_0}\cdots Z_n^{a_n}$ 中，非负整数指数满足 $\sum a_i=k$，组合计数为 $\binom{n+k}{n}$。这些单项式独立并张成，故由定理这就是截面空间的维数。$\mathbb P^2$ 的 $k=2$ 情况可取 $Z_0^2,Z_0Z_1,Z_0Z_2,Z_1^2,Z_1Z_2,Z_2^2$。除以 $Z_0^2$ 后，在 $U_0$ 的系数是 $1,x,y,x^2,xy,y^2$。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3** 改用另一个局部非零标架时，系数只乘一个全纯单位，不改变 Taylor 零阶。令 $F(Z_0,Z_1)$ 为对应的非零齐次式，$f(z)=F(1,z)$ 是次数为 $d\le k$ 的非零多项式。由代数基本定理，$U_0$ 上全部零阶相加为 $d$。无穷远处在 $U_1$ 中以 $w=Z_0/Z_1$ 为坐标，系数 $F(w,1)=w^k f(1/w)$，在 $w=0$ 的最低幂次为 $k-d$，其系数是 $f$ 的首项系数。总数 $d+(k-d)=k$，包括 $k=d$ 时无无穷远零点的情形。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4** $\mathcal O(0)$ 按定义平凡，$k<0$ 时连非零截面都不存在。若 $k>0$ 且给定非零截面，从其非零点取一条射影直线（因为 $n\ge1$）。齐次式限制到这条直线对应的二维线性空间，仍是一个非零 $k$ 次齐次式，故由上一题在直线上至少有一个零点。于是没有处处非零的全纯截面，因此也就不全纯平凡。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5** 三个二次式不会同时为零，且换齐次代表时都乘同一个非零平方，所以映射良定义。像满足 $u^2v^2=(uv)^2$。在 $u\ne0$ 的图，以 $\zeta=v/u$，像的 $U_0$ 坐标正是 $(\zeta,\zeta^2)$；而在该图内曲线方程就是 $Z_2/Z_0=(Z_1/Z_0)^2$，故第一坐标给出全纯逆。在 $v\ne0$ 的图，以 $\eta=u/v$，像的 $U_2$ 坐标为 $(\eta^2,\eta)$，第二坐标给出全纯逆。曲线若 $Z_0$ 与 $Z_2$ 同时为零，则由方程 $Z_1=0$，不是射影点，故这两个图确实覆盖曲线；两张局部逆在重叠上相同，完成双全纯对应。

</div>

[返回第五十章习题](50_projective_space_and_homogeneous_line_bundles.md#习题)

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1** $w=z^{-1}$ 给 $dw=-z^{-2}\,dz$。在 (51.1) 中取 $\omega_0=dz,\ \omega_1=-dw$，所以 $\omega_1=z^{-2}\omega_0$。而 $\mathcal O(-2)$ 的标架过渡因子是 $(Z_1/Z_0)^{-2}=z^{-2}$，两者相同。这里若直接选 $dw$ 也可作标架，只会额外出现对该图的常数符号，不会改丛的同构类。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2** 对交到该子空间的一张标准图，非零分母只会在前 $m+1$ 个坐标中出现。代入最后 $n-m$ 个坐标为零，原势 $\log\sum_{j=0}^n|Z_j/Z_i|^2$ 恰变成较低维的势。全纯包含使 $\partial\bar\partial$ 与拉回交换，所以形式也精确吻合。于是该子空间上的 $m$ 次楔积积分按 (51.7) 的 $m$ 维版本等于一。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3** 用 (51.6) 及同一径向代换积分到 $R$ 即得
$$
 \int_{\|z\|_2<R}\omega_{\mathrm{FS}}^n
 =2n\int_0^R\frac{r^{2n-1}}{(1+r^2)^{n+1}}\,\mathrm dr
 =\left(\frac{R^2}{1+R^2}\right)^n.
$$
当 $R\to\infty$ 时右边趋于一，得到整个仿射图的积分，也即整个 $\mathbb P^n$ 的积分，因为补上的超平面没有该光滑体积。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4** 各局部平方范数从 $h_i$ 变为 $bh_i$，所以第一 Chern 形式的差等于
$$
       -\frac{i}{2\pi}\partial\bar\partial\log b
        =d\left(-\frac{i}{2\pi}\bar\partial\log b\right).
$$
$\log b$ 是全局光滑函数，故右端的原形式全局有意义。拉回任一无边界的紧致复曲线后仍是外微分，Stokes 定理使其积分为零，因此原形式的积分不变。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5** 全局全纯顶形式是 $K_{\mathbb P^n}$ 的全纯截面。由 (51.3)，丛为 $\mathcal O(-n-1)$，指数严格负；定理 50.1 因而排除了任何非零截面。相应度量的第一 Chern 形式为 $-(n+1)\omega_{\mathrm{FS}}$，在标准射影直线上的积分由第二题给 $-(n+1)$。任意射影直线可通过酉线性坐标变换移到标准直线：从定义它的二维线性空间选正交标准基并扩到全空间。酉变换保持齐次代表的欧氏范数，换成目标图的归一代表时只差一个非零全纯倍数，故 (51.4) 不变。于是任意射影直线都给相同积分。

</div>

[返回第五十一章习题](51_canonical_bundle_and_fubini_study_form.md#习题)

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1** 齐次梯度是 $(Z_2,-2Z_1,Z_0)$，不会在非零向量处同时为零，因此 $C$ 光滑。参数式由相同次数且无共同零点的齐次式组成，定义全纯映射到 $C$。在 $Z_0\ne0$ 的曲线上，归一坐标必为 $[1:x:x^2]$，参数逆是 $[1:x]$；在 $Z_2\ne0$ 处同理，逆为 $[Z_1/Z_2:1]$。这两图覆盖 $C$：若 $Z_0=Z_2=0$，关系强制 $Z_1=0$。逆在重叠处因方程相合，故为双全纯。

把 $\mathbb P^1$ 上 $\mathcal O(-1)$ 的一枚局部标架 $(u,v)$ 送到 $(u^2,uv,v^2)$，换标架乘 $a$ 时像乘 $a^2$，而新向量张成 $\nu([u:v])$ 的重言线。于是 $\nu^*\mathcal O(-1)\simeq\mathcal O(-2)$，取对偶得 $\nu^*(\mathcal O(1)|_C)\simeq\mathcal O(2)$。伴随公式给 $K_C\simeq\mathcal O(2-2-1)|_C=\mathcal O(-1)|_C$，拉回即 $\mathcal O(-2)$。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2** 任选 $a^d=-1$，则 $[1:a:0:\cdots:0]$ 为一点。偏导为 $dZ_k^{d-1}$，非零向量上至少一项非零，故光滑。取 $Z_i\ne0$，$V$ 表示的切向量是曲线 $\epsilon\mapsto [Z+\epsilon V]$ 在零处的导数；在仿射坐标，其各分量为 $(V_k Z_i-Z_k V_i)/Z_i^2$，所以任一仿射切向量可如此表示，且代表的核恰为 $\mathbb C Z$。沿这条曲线，对局部方程求导给
$$
 \left.\frac{d}{d\epsilon}\frac{F(Z+\epsilon V)}{(Z_i+\epsilon V_i)^d}\right|_{\epsilon=0}
     =dZ_i^{-d}\sum_k Z_k^{d-1}V_k ,
$$
因为含 $F(Z)$ 的项为零。这个读数必须为零才是 $T_p X$ 的向量。加上 $cZ$ 只会多出 $c\sum_k Z_k^d=0$。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3** 对 $H$ 上的任一点，可选某 $i<n$ 使 $Z_i\ne0$。用 $t=Z_n/Z_i$ 作横坐标，$H$ 由 $t=0$ 定义，$dt$ 在 $H$ 上非零。一次式给 (52.3) 的满射，故 $N_{H/\mathbb P^n}\simeq\mathcal O(1)|_H$。换成 $t^m$，微分是 $m t^{m-1}dt$，在 $H$ 上为零，不能给出法向方向的商映射。$t^m$ 与 $t$ 的零点集合相同，但它不是光滑横坐标，也不是一阶消失的局部方程，不能拿 $m$ 来计算作为子流形的法丛。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4** 令 $f_{i,a}=F_a(\sigma_i)$。微分独立意味着其 Jacobian 在每个公共零点秩为 $r$，所以全纯隐函数定理给出余维 $r$ 的子流形，切空间是这 $r$ 个微分的公共核。在公共零集上，每个微分换图乘 $(Z_i/Z_j)^{d_a}$，因此将第 $a$ 分量乘上 $e_i^{(d_a)}$ 得全局满射
$$
     T\mathbb P^n|_X\longrightarrow\bigoplus_{a=1}^{r}\mathcal O(d_a)|_X .
$$
核是 $TX$，从而目标就是法丛。对偶列中，取 $r$ 个余法列向量先作楔积，再与 $T^*X$ 的局部标架提升楔积；改变提升会插入多一个余法向量，楔积为零。得到 $K_{\mathbb P^n}|_X\simeq\det N_{X/\mathbb P^n}^*\otimes K_X$。法丛行列式为 $\mathcal O(\sum_a d_a)|_X$，而环境典范丛指数为 $-n-1$，遂得 $K_X\simeq\mathcal O(\sum_a d_a-n-1)|_X$。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5** 沿 $L$ 有全纯子丛链 $TL\subset TS|_L\subset T\mathbb P^3|_L$。将外两项先模去 $TL$ 便有满射
$(T\mathbb P^3|_L)/TL\to(T\mathbb P^3|_L)/(TS|_L)$；
核为 $(TS|_L)/TL$，三项按定义就是题中的丛。选齐次线性坐标使 $L=\{Z_2=Z_3=0\}$，两个线性方程横截，故上一题给 $N_{L/\mathbb P^3}\simeq\mathcal O(1)|_L^{\oplus2}$；(52.3) 给右项为 $\mathcal O(d)|_L$。局部选核的标架与右项标架的任一提升作楔积；提升差在核中，这给出中项行列式等于两端行列式的张量积。故 $N_{L/S}\simeq\mathcal O(2-d)|_L$，在 $d=4$ 时为 $\mathbb P^1$ 上的 $\mathcal O(-2)$。

</div>

[返回第五十二章习题](52_smooth_projective_hypersurfaces_and_adjunction.md#习题)

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1** 记 $f=z-xy$。在 $z$ 列中 $f_z=1$、符号为 $(-1)^2=1$，因此留数为 $g(x,y,xy)\,dx\wedge dy$。在 $y\ne0$ 的部分，$f_x=-y$，第一列的符号为 $1$，故另一式为 $-g(x,y,xy)\,dy\wedge dz/y$。曲线上 $dy\wedge dz=y\,dy\wedge dx=-y\,dx\wedge dy$，于是两式完全相同。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2** $f_x(a,0)=3a^2\ne0$，故隐函数定理把 $x$ 写成 $y$ 的全纯函数，$y$ 是局部坐标。选等于 $1$ 的立方根分支，$x=a(1+y^3)^{1/3}=a+(a/3)y^3+O(y^6)$。由 (53.2) 第一列给 $\alpha=dy/(3x(y)^2)$，故在 $y=0$ 时的系数是 $1/(3a^2)$，非零。另一个公式 $-dx/(3y^2)$ 在 $y=0$ 形式上是 $0/0$；展开有 $x'(y)=a y^2+O(y^5)$，消去 $y^2$ 得到同一个系数 $-a/3=1/(3a^2)$。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3** 根据 (53.2)–(53.3)，留数形式的零点正是 $G$ 在曲线上的零点，即 $[0:1:b]$，$b^4=-1$，共有四个不同的点。它们都在 $U_1$ 中。用 $u=Z_0/Z_1,v=Z_2/Z_1$，曲线方程是 $u^4+1+v^4=0$，各点处 $f_v(0,b)=4b^3\ne0$。故 $u$ 是局部坐标；(53.2) 中第二列负号与 $\omega_1=-du\wedge dv$ 的负号抵消，给 $\alpha=u\,du/(4v(u)^3)$。分母是单位，因此四处都恰好一阶，其他点不消失。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4** Fermat 梯度在曲面的齐次代表上处处非零。这里 $d-n-1=4-3-1=0$，故在所有图上以 $\omega_i/F(\sigma_i)$ 取留数，按 (53.3) 拼成全局二形式。因 $G=1$，它在每点都不为零。在 $U_0$ 中 $\omega_0=dx_1\wedge dx_2\wedge dx_3$，有 $f=1+x_1^4+x_2^4+x_3^4$。在指定点 $f_{x_1}=4a^3\ne0$，所以 $(x_2,x_3)$ 为局部曲面坐标，留数为 $dx_2\wedge dx_3/(4x_1^3)$，在该点的系数为 $1/(4a^3)$。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5** 在 $x=0,y\ne0$ 上，$f_x=y$，留数为 $dy/y$。在 $y=0,x\ne0$ 上，$f_y=x$，留数为 $-dx/x$。各支补上原点时出现一阶极点，一维系数分别为 $+1$ 和 $-1$。原点处 $df=d(xy)=0$，整个零集也不是一张光滑超曲面；(53.1) 要求在所论点能选择 $df(\nu)=1$，在原点不能。因此光滑部分的全纯性与向各支补点后的极点没有矛盾。

</div>

[返回第五十三章习题](53_poincare_residue_and_plane_curves.md#习题)

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1** 允许为负的指标只有 $0,2$，而指数和必须是 $-2$。第一项和第三项都满足条件；第二项含 $Z_1^{-1}$，交集中 $Z_1$ 可以为零，因此不行；第四项指数和为 $0$，不是该次数的截面。在第 $0$ 张标架中令 $z_2=Z_2/Z_0$，用齐次函数除以 $Z_0^{-2}$ 得到局部系数。两项的系数分别为 $z_2,z_2^{-1}$，都在 $z_2\ne0$ 上全纯。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**54.2** 两个指数函数的常数项都是 $1$。在 $e^{Z_2/Z_0}$ 的第 $m\ge1$ 项中，指数为 $(-m,0,m)$，负集是 $\{0\}$；在 $e^{Z_2/Z_1}$ 的第 $m\ge1$ 项中，负集是 $\{1\}$。因此保留负集包含于 $\{0\}$ 的子级数是 $e^{Z_2/Z_0}+1$，全纯于 $D_{\{0\}}$。换成 $\{2\}$，没有一个非常数项满足条件，只剩常数 $2$，甚至在全空间都全纯。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**54.3** 交集上将非负幂吸收到 $-s_0$ 中，得到 $s_0(z)=-(1+z^2)$；将 $z^{-3}$ 写成 $z^{-3}s_1(1/z)$，取 $s_1(w)=1$。于是规范余项是 $r(z)=2z^{-2}-z^{-1}$。若换成任意其他整函数，$s_0$ 仍只能含非负幂，而 $z^{-3}s_1(1/z)$ 的所有幂次均不超过 $-3$。由 Laurent 展开的唯一性，$-2,-1$ 次系数无法改变，所以该余项不能进一步消掉。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**54.4** 令 $\beta_j=-\alpha_j-1$，三个 $\beta_j$ 都是非负整数，并且总和为 $2$。分法只有 $2+0+0$ 和 $1+1+0$（考虑各指标的排列），所以负指标恰是 $(-3,-1,-1)$ 与 $(-2,-2,-1)$ 的所有排列，各三项，共六项。一般情形中 $n+1$ 个 $\beta_j$ 的总和为 $-k-(n+1)$。右侧非负才有解；若非负，只需让第 $0$ 个指标吸收全部和，即构造一组解。因此条件是 $k\le-(n+1)$。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5** 在 $k=-2$ 时，唯一既不能吸收到第 $0$ 图、也不能吸收到第 $1$ 图的幂次是 $-1$。$e^{1/z}$ 的该项是 $z^{-1}$，所以规范余项 $r=z^{-1}$。取
$$
                   s_0(z)=-(e^z+1),\qquad
                   s_1(w)=\frac{e^w-1-w}{w^2},
$$
并于 $w=0$ 定义 $s_1(0)=1/2$。该定义给出整函数，因为分子从 $w^2/2$ 开始；对 $z\ne0$，$z^{-2}s_1(1/z)=e^{1/z}-1-z^{-1}$，代回正好给 $a-r$。

</div>

[返回第五十四章习题](54_laurent_cochains_on_projective_charts.md#习题)

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**55.1** 在三重交集上，
$(\delta c)_{012}=c_{12}-c_{02}+c_{01}=0-M+M=0$。
取 $b_0=-M,\ b_1=b_2=0$，则 $(\delta b)_{01}=(\delta b)_{02}=M$，而 $(\delta b)_{12}=0$。分量 $b_0$ 在 $U_0$ 全纯；在 $U_1$ 中却允许 $Z_0=0$，所以 $M$ 不全纯，不能作为 $b_1$。这与 $S(M)=\{0\}$ 不包含于 $\{1\}$ 是同一条件。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**55.2** 负指数和为 $-4$ 时，只能将 $(-2,-1,-1)$ 的 $-2$ 放到任一坐标，因此取
$$
    (Z_0^2Z_1Z_2)^{-1},\qquad
    (Z_0Z_1^2Z_2)^{-1},\qquad
    (Z_0Z_1Z_2^2)^{-1}.
$$
它们在顶阶交集上全纯且自动上闭。任意一阶上链在每个分量中最多允许两个坐标带负指数，所以其上边界的三个指定系数均为零。由系数唯一性，这三个类线性独立；而其他负集不全的系数由 (55.3) 消掉，故它们张成。次数变成 $-3$ 时，三个负指数只能全为 $-1$，所以只剩一类 $(Z_0Z_1Z_2)^{-1}$。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**55.3** (55.1) 给 $(\delta c)_{0123}=c_{123}-c_{023}+c_{013}-c_{012}=-(\mu+\lambda)M$，故上闭充要为 $\mu=-\lambda$。当 $p=1$，(55.2) 的唯一可能非零低阶分量必须既含 $0,2$ 又不含重复指标 $1$，故为 $b_{02}=c_{102}=-c_{012}=-\lambda M$。于是 $(\delta b)_{012}=-b_{02}=\lambda M$、$(\delta b)_{023}=b_{02}=-\lambda M$，另外两项为零，恰为原上链。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**55.4** 若 $k\ge0$，只有 $q=0$ 项，$\binom{k+n}{n}=(k+1)\cdots(k+n)/n!$。若 $-n\le k\le-1$，所有项都为零，而乘积中 $j=-k\in\{1,\ldots,n\}$ 的因子 $k+j$ 是零。若 $k\le-n-1$，只有 $q=n$ 项，交替和是
$$
             (-1)^n\binom{-k-1}{n}
                =\frac{(-1)^n(-k-1)\cdots(-k-n)}{n!}
                =\frac{(k+1)\cdots(k+n)}{n!}.
$$
三段覆盖所有整数 $k$。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**55.5** 边界项的每个 Laurent 单项式至少有一个非负指数，乘非负指数的齐次多项式后，该坐标仍非负。因此换代表元并不影响全负向量 $(-1,\ldots,-1)$ 的系数。取顶阶基 $Z^\alpha$ 的互补多项式 $Z^\beta$，其中 $\beta_j=-1-\alpha_j\ge0$，$\sum_j\beta_j=m$，则两者乘积提供值 $1$。与不同的多项式单项式相乘时，至少一个坐标指数不等于 $-1$，给值 $0$。互补规则在两组基之间是一一对应，配对矩阵在匹配顺序下是单位矩阵，故两边都非退化。

</div>

[返回第五十五章习题](55_cech_cohomology_of_projective_line_bundles.md#习题)

## 第五十六章

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**56.1** $H_1=e^x+x^3$ 和 $H_2=e^x+xy$ 均在 $y=x^2$ 上等于给定函数，且两者之差为 $x(y-x^2)\not\equiv0$。任意整函数 $B$ 若在 $X$ 上为零，对实参数 $s\in[0,1]$ 用微积分基本定理得
$$
          B(x,y)=(y-x^2)\int_0^1 B_y\bigl(x,x^2+s(y-x^2)\bigr)\,ds .
$$
被积函数对 $(x,y)$ 全纯，对参数连续；在每个紧多圆盘及其稍大邻域上，参数和自变量的像仍在一个紧集内，各偏导有共同界，故可逐坐标将 Cauchy 公式与这段实积分交换。于是积分定义整函数，包含 $y=x^2$ 处，而不是仅在补集的形式商。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**56.2** 写 $\widetilde h=h_2+\chi tg$ 并用 $t,g,h_2$ 全纯，得到 $\bar\partial\widetilde h=tg\,\bar\partial\chi$。商的光滑延伸为 $g\,\bar\partial\chi$，其 $\bar\partial$ 为零：$\bar\partial g=0$ 且 $\bar\partial^2\chi=0$。显式取 $u=\chi g$，有 $\bar\partial u=g\,\bar\partial\chi$，故 $\widetilde h-tu=h_2$，仍等于原数据于 $X$，且全纯。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**56.3** 写 $a(x)=\sum_{j\in\mathbb Z} a_j x^j$。令 $A(x)=\sum_{j\ge0}a_jx^j$，$B(y)=\sum_{j\ge1}a_{-j}y^j$。对 $A$ 的系数可在任意大的 $|x|=R$ 上取 Cauchy 界，故内半径可任意大；对 $B$，任意小半径 $|x|=r>0$ 给 $|a_{-j}|\le (\max_{|x|=r}|a|)r^j$，所以同样收敛到整函数。取 $H(x,y)=A(x)+B(y)$。在 $xy=1$ 上 $y=x^{-1}$，这两项合成原 Laurent 级数，因而 $H|_X=a(x)$。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**56.4** 由 (56.3)，维数是射影平面上次数 $m$ 与次数 $m-2$ 的齐次截面维数之差。若 $m<0$，两者皆零；$m=0,1$ 时分别为 $1,3$；若 $m\ge2$，差为
$\binom{m+2}{2}-\binom{m}{2}=2m+1$。
所以 $m\ge0$ 统一为 $2m+1$。对标准二次曲线，练习 52.1 的参数化拉回 $\mathcal O(1)|_C$ 得 $\mathcal O(2)$；取张量幂（负次用对偶）后为 $\mathcal O(2m)$ 在 $\mathbb P^1$ 上。其全局截面在 $m\ge0$ 时由 $2m$ 次二元齐次式张成，维数 $2m+1$，在 $m<0$ 时为零，完全相符。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**56.5** 在 $\mathbb P^3$ 中次数 $m\ge0$ 的齐次式有 $\binom{m+3}{3}$ 个独立单项式。$m=3$ 时 (56.3) 的核次数为 $-1$，故限制后维数 $\binom63=20$。$m=4$ 时核次数为 $0$，只有常数乘定义式 $F$ 这一条关系；限制后维数为 $\binom73-1=34$。满射同时保证这两次计算没有遗漏不来自齐次多项式的截面。

</div>

[返回第五十六章习题](56_holomorphic_extension_and_projective_restriction.md#习题)

## 第五十七章

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**57.1** 在 $L$ 上写成 $[Z_0:Z_1:-Z_0]$，此时 $F=Z_1^3$。唯一交点是 $[1:0:-1]$，因为 $Z_0=Z_1=0$ 不是射影点；沿直线以 $Z_1/Z_0$ 作坐标，重数 $3$。在 $C$ 上取 $x=Z_1/Z_0,t=1+Z_2/Z_0$，局部方程为 $x^3+t(3-3t+t^2)=0$。$t$ 偏导在交点为 $3$，故 $x$ 是曲线局部坐标，且 $t=-x^3/(3-3t+t^2)$ 有恰三阶零点。$t$ 是所给直线截面的局部系数，因此两边重数一致。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**57.2** 零点在 $Z_1=0$，即 $[1:0:b]$ 且 $b^4=-1$；极点在 $Z_0=0$，即 $[0:1:b]$ 且 $b^4=-1$。没有 $Z_0=Z_1=0$ 的曲线上点，所以两表不相交。在零点的 $U_0$ 图中，令 $x=Z_1/Z_0,y=Z_2/Z_0$，曲线方程对 $y$ 的偏导 $4b^3\ne0$，故 $x$ 是局部坐标，函数是 $x$ 并有简单零点。对极点在 $U_1$ 图中调换 $Z_0,Z_1$ 即得 $u=Z_0/Z_1$ 为坐标，函数是 $1/u$，有简单极点。因而总阶是四个 $+1$ 加四个 $-1$，不是在同一点消去。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**57.3** 伴随与限制同构给 $K_C$ 的全局截面由次数 $5-3=2$ 的齐次式唯一表示，有 $\binom42=6$ 个独立单项式。非零分子 $G=Z_0^2$ 对应非零微分，只可能在 $Z_0=0$ 处有零点。该处五个点为 $[0:1:b]$，$b^5=-1$。在 $U_1$ 令 $u=Z_0/Z_1,v=Z_2/Z_1$，曲线方程对 $v$ 的偏导 $5b^4\ne0$，故 $u$ 是每一点的局部坐标。留数局部为 $u^2\,du/(5v(u)^4)$，系数的分母非零，因此每个点是二阶零点，总重数 $10=5(5-3)$。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**57.4** 用 $\nu([u:v])=[u^2:uv:v^2]$ 将 $C$ 认作 $\mathbb P^1$，令 $z=v/u$。微分 $dz$ 在有限坐标处处非零；到 $u=0$ 用 $w=1/z$，有 $dz=-w^{-2}\,dw$，这是一个二阶极点。因此总阶为 $-2$，和 $2(2-3)=-2$ 一致。若有非零全纯一形式，它与 $dz$ 的商将是亚纯函数，所以两者的总阶相同；但全纯截面的阶处处非负，在这里计算不出负总阶，故不可能存在。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**57.5** 该限制是 $\mathcal O(m)|_C$ 上的一份非零全纯截面。选不过整条曲线、且自身不包含于曲线的直线 $\ell=0$（按 (57.2) 可从曲线外一点选），则 $G|_C/(\ell|_C)^m$ 是非零亚纯函数。其阶总和为零，而 $(\ell|_C)^m$ 的总阶为 $md$，所以 $G|_C$ 的零点总重数就是 $md$。若在公共零点处 $df,dg$ 线性独立，则 $dg$ 在一维 $\ker df=T_p C$ 上非零：否则 $dg$ 必是 $df$ 的倍数。故 $g|_C$ 在该点一阶消失，每个点只计一次，正好有 $md$ 个不同的点。

</div>

[返回第五十七章习题](57_degree_and_canonical_forms_of_plane_curves.md#习题)

## 第五十八章

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**58.1** 在 $(p+2,q)$ 处是 $\delta^2c$，在 $(p,q+2)$ 处是 $(-1)^{2p}\bar\partial^2c$，两者各自为零。在 $(p+1,q+1)$ 处，先做 $\bar\partial$ 的项为 $(-1)^p\delta\bar\partial c$；先做 $\delta$ 的项为 $(-1)^{p+1}\bar\partial\delta c$，因为横指标已经升了一次。两次操作交换，故这两个项相消。若去掉符号，反而得到 $2\bar\partial\delta c$；例如光滑零阶上链在一个重叠上两分量的差可以是 $\bar z$，其 $\bar\partial=d\bar z\ne0$。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**58.2** 取 $b_i=\sum_j\rho_j c_{ji}$，则 $\delta b=c$ 由 $\delta h+h\delta=1$ 与 $\delta c=0$ 得到。重叠上 $b_j-b_i=c_{ij}$ 全纯，故 $-\bar\partial b_i$ 并成全局光滑闭形式 $\eta$。在总复形中 $D b=c+\bar\partial b$，所以 $c-D b$ 正是 $\eta$ 的限制。若 $\eta=\bar\partial u$ 对一个全局光滑 $u$，则 $b_i+u|_{U_i}$ 的 $\bar\partial$ 为零，而其交替差仍然是 $c$；这就给出全纯原上链。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**58.3** 写 $z_j=Z_j/Z_0$，则 $U_{\{0,2\}}\simeq\mathbb C_{z_1}\times\mathbb C^*_{z_2}$。$\psi=|z_1|^2+|z_2|^2+|z_2|^{-2}$。对 $|z_2|^{-2}=(z_2\bar z_2)^{-1}$ 先按 $z_2$ 后按 $\bar z_2$ 求偏导得 $|z_2|^{-4}$，所以 Levi 矩阵是 $\operatorname{diag}(1,1+|z_2|^{-4})$，始终正定。若 $\psi\le M$ 且 $M>0$，有 $|z_1|\le\sqrt M$、$M^{-1/2}\le|z_2|\le\sqrt M$。于是子水平集闭且有界，并远离被删去的 $z_2=0$，故紧；无满足条件的点时结论也成立。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**58.4** 在 $U_0$ 取 $b_0=-(1-\chi)z^{-1}e_0^{(-2)}$，因 $1-\chi$ 在零附近为零而光滑。于 $U_1$ 取 $b_1=\chi z^{-1}e_0^{(-2)}=\chi z e_1^{(-2)}$，在 $w=1/z=0$ 附近以零延伸（那里 $\chi=0$）。于是 $b_1-b_0=c_{01}$。按上一题的符号，全局形式在交集上为 $-z^{-1}\bar\partial\chi\,e_0^{(-2)}$，在两个端点附近为零，且闭。齐次写法是 $c_{01}=Z_0^{-1}Z_1^{-1}$（把第 0 图系数乘 $Z_0^{-2}$）。这是第五十五章的全负基，故 Čech 类非零；由 (58.3)，所给的 Dolbeault 类也非零。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**58.5** 对 $k=-1$，零阶因 $k<0$ 为零；顶阶要求 $k\le -n-1$，在 $n\ge1$ 不成立；其余阶也为零。因此系数 $\mathcal O(-1)$ 时没有任何非零组。典范丛 $K_{\mathbb P^n}\simeq\mathcal O(-n-1)$，唯一非零组在 $q=n$，维数为 $\binom{n}{n}=1$。第 $n$ 阶所有图的交集上，$Z_0^{-1}\cdots Z_n^{-1}$ 是它的全纯 Čech 代表元。

</div>

[返回第五十八章习题](58_cech_dolbeault_comparison_on_projective_space.md#习题)

## 第五十九章

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**59.1** 在三组两重交集上取零次齐次函数
$$
      b_{12}=\frac{Z_0^2}{Z_1Z_2},\qquad
      b_{02}=-\frac{Z_1^2}{Z_0Z_2},\qquad
      b_{01}=\frac{Z_2^2}{Z_0Z_1}.
$$
每项的分母只用各自交集上非零的坐标，故确实全纯。由符号 $(+,-,+)$，$(\delta b)_{012}=F/(Z_0Z_1Z_2)$。因此 $c=r b$ 在曲线上闭合，(59.2) 除以 $F$ 得连接类 $[(Z_0Z_1Z_2)^{-1}]$。这是 $V(-3)$ 的全负基，所以非零，连同 $c$ 的上同调类也非零。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**59.2** 零阶由 (56.3) 只有常数，维数 $1$。这里 $n=3,d=4,m=0$，中间阶 $q=1$ 在 $0<q<n-1$ 范围内，故为零。由 (59.7) 二阶是 $H^0(X,\mathcal O(0)|_X)^*$，维数 $1$，而三阶及以上为零。$K_X\simeq\mathcal O(4-3-1)|_X=\mathcal O(0)|_X$，所以与最高次全纯形式对偶的是二阶这组。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**59.3** 对平面曲线 $n=2$，(59.7) 右边的次数为 $d-m-3$。取 $m=d-3$ 时次数为零，右侧是常数截面空间的对偶，故一阶维数 $1$，配对另一侧由常数 $1$ 张成。取 $m=d-2$ 时次数为 $-1$，(56.3) 表明负次数的全局截面为空（环境同次数空间为零而限制满射），故一阶维数 $0$。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**59.4** $V(-5)$ 的六列取 $(-3,-1,-1)$ 的三种排列在先，$(-2,-2,-1)$ 的三种排列在后。对前一类，乘 $F$ 后恰有一项将指数 $-3$ 加 $2$ 变成 $-1$，其余项有非负指数；对后一类，任一项都使某坐标指数非负。因此在目标基 $Z_0^{-1}Z_1^{-1}Z_2^{-1}$ 下矩阵是 $(1,1,1,0,0,0)$，核维数 $5$。用坐标变换
$[X_0:X_1:X_2]=[Z_0+iZ_1:iZ_2:Z_0-iZ_1]$
可将 $C$ 写成 $X_0X_2=X_1^2$，其参数化拉回 $\mathcal O(1)|_C$ 为 $\mathcal O(2)$，故次数 $-3$ 拉回 $\mathcal O(-6)$。对 $\mathbb P^1$ 的标准覆盖，(55.4) 给一阶维数 $5$，这与 (59.7) 的核计算一致。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**59.5** 各组有限维，由 (59.3) 的交替维数相消，曲线的交替和为环境 $\mathcal O(m)$ 的交替和减去环境 $\mathcal O(m-d)$ 的交替和。练习 55.4 给环境 $n=2$ 时次数 $k$ 的交替和 $P(k)=(k+1)(k+2)/2$，对负整数也成立。因此
$$
           \chi(m)=P(m)-P(m-d)=dm+\frac{d(3-d)}{2}
                                 =dm+1-g_{\mathrm{an}},
$$
最后一步使用 $g_{\mathrm{an}}=(d-1)(d-2)/2$。该式计算的是给定曲线中这些限制线丛，对任意别的线丛未作推断。

</div>

[返回第五十九章习题](59_cech_restriction_sequence_for_projective_hypersurfaces.md#习题)

## 第六十章

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**60.1** $Z_0=1$ 的纤维标架是 $\sigma_0=(1,z_1,\ldots,z_n)$，核中的映射把它送到 $b\sigma_0$，故第一箭头如题。给定 $a$，曲线 $t\mapsto[\sigma_0+t a]$ 的第 $j$ 个仿射坐标是 $(z_j+t a_j)/(1+t a_0)$，其在 $t=0$ 的导数为 $a_j-z_j a_0$，这给第二箭头。前一箭头单射，因为其第零坐标为 $b$；第二箭头满射，因为任意目标 $(v_j)_{j\ge1}$ 可选 $a_0=0,a_j=v_j$；其核恰为 $a_j=z_j a_0$，即第一箭头的像。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**60.2** 在另一图 $w=1/z$，换坐标得 $p(z)\partial_z=-w^2p(1/w)\partial_w$。若 $p(z)=\sum_{k\ge0}a_k z^k$ 在整个有限图全纯，则后一系数的 Laurent 幂为 $2-k$，每个幂来自唯一的 $k$。要在 $w=0$ 全纯，所有 $k>2$ 的系数必须为零；反之次数至多二时右式是全纯多项式。用 (60.2) 的坐标速度公式，$A$ 的速度为 $A_{10}+(A_{11}-A_{00})z-A_{01}z^2$。例如取
$$
                          A=\begin{pmatrix}0&-a_2\\a_0&a_1\end{pmatrix}
$$
即可。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**60.3** 在 $p=[Z]$，速度由 $A Z$ 模 $\mathbb C Z$ 给出，所以零点恰是 $A$ 的特征方向。对角条目各不相同，故正好是 $n+1$ 个坐标轴点 $[e_i]$。在该点所在 $Z_i\ne0$ 的图中，$e^{tA}$ 使 $z_j=Z_j/Z_i$ 变成 $e^{t(\lambda_j-\lambda_i)}z_j$，速度为 $(\lambda_j-\lambda_i)z_j$。线性化是对角矩阵 $\operatorname{diag}(\lambda_j-\lambda_i)_{j\ne i}$，其条目均不为零，因此可逆。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**60.4** 写 $W=U\oplus V$，其中 $U=\mathbb C^{m+1},V=\mathbb C^{n-m}$ 为固定的两个线性空间。在 $p\in\mathbb P(U)$，有 $\ell\subset U$ 和 $W/\ell=(U/\ell)\oplus V$，这个分解依赖固定的补空间但随点全纯。由 (60.1)，限制切丛分解为 $\operatorname{Hom}(L,U/L)\oplus\operatorname{Hom}(L,V)$。第一项本来就是 $T\mathbb P^m$，且是嵌入的切映射的像（沿 $U$ 移动代表）；第二项是 $\mathcal O(1)\otimes V$，便是所求直和与法丛。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**60.5** 令 $P_A(Z)=dF_Z(AZ)=d\sum_{i,j}A_{ij}Z_i^{d-1}Z_j$。沿 $t\mapsto[e^{tA}Z]$ 计算局部方程 $F/Z_i^d$ 的导数，若 $F(Z)=0$，分母的微分项乘 $F(Z)$ 因而消去；故切向条件等价于 $P_A$ 在 $X$ 上消失。$P_A$ 是 $d$ 次齐次式，(56.3) 的核计算使其为 $c F$，其中 $c$ 常数。$d\ge3$ 时 $Z_i^{d-1}Z_j$（$i\ne j$）彼此不同，且没有出现在 $F$ 中，于是 $A_{ij}=0$ 对 $i\ne j$。比较 $Z_i^d$ 给 $d A_{ii}=c$ 对所有 $i$ 成立，所以 $A=(c/d)\mathrm{Id}$，由 (60.4) 速度确为零。

</div>

[返回第六十章习题](60_projective_euler_sequence_and_vector_fields.md#习题)

## 第六十一章

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**61.1** 对 $\mathcal O(-1)$，$H=S$，故 $A=\partial\log S$，$R=\bar\partial\partial\log S=-\partial\bar\partial\log S$（线丛的一形式自楔为零）。乘 $i/(2\pi)$ 给 $c_1=-\omega_{\mathrm{FS}}$。对偶标架范数平方为 $H'=S^{-1}$，所以 $A'=-\partial\log S$、$R'=\partial\bar\partial\log S$、$c_1'=\omega_{\mathrm{FS}}$；两者符号恰相反。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**61.2** 正交直和度量矩阵为 $\operatorname{diag}(H_E,H_F)$，所以 $\log\det H_{E\oplus F}=\log\det H_E+\log\det H_F$，(61.4) 给相加公式。与线丛作张量积时，一枚线丛标架的平方范数 $h_L$ 使度量矩阵变为 $h_L H_E$，其行列式为 $h_L^r\det H_E$。取对数再用 (61.4) 得 $c_1(E\otimes L)=c_1(E)+r c_1(L)$。两个关系在各局部标架成立，两端都是全局形式，故全局相等。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**61.3** $(e^f H)^{-1}\partial(e^f H)=H^{-1}\partial H+(\partial f)\mathrm{Id}$，故联络多出 $(\partial f)\mathrm{Id}$。因行列式乘上 $e^{rf}$，第一 Chern 形式多出 $-\frac{ir}{2\pi}\partial\bar\partial f=d(-\frac{ir}{2\pi}\bar\partial f)$。拉回紧致闭复曲线后仍为外微分，Stokes 定理给积分零，因此积分不变。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**61.4** $A=\operatorname{diag}(\bar z\,dz,-\bar z\,dz)$，因为每个标架分量的对数范数平方为 $\pm z\bar z$。由 (61.3)，
$$
       R=\operatorname{diag}(d\bar z\wedge dz,-d\bar z\wedge dz).
$$
迹为零，故 $c_1=0$；但两对角分量都非零，所以 $\nabla^2\ne0$，不是平坦联络。其行列式度量恒为 $1$，只说明行列式线丛的联络平坦，与上面的计算相符。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**61.5** (61.6) 与第五十一章的线性嵌入限制公式给 $j^*c_1=(n+1)\omega_{\mathrm{FS}}$。因为 $\int_{\mathbb P^m}\omega_{\mathrm{FS}}^m=1$，所求为 $n+1$。切丛分裂的直和度量使两部分贡献分别为 $(m+1)\omega_{\mathrm{FS}}$ 与 $(n-m)\omega_{\mathrm{FS}}$，因为 $\mathcal O(1)$ 各有一份正的 $\omega_{\mathrm{FS}}$。两者之和仍为 $(n+1)\omega_{\mathrm{FS}}$，给同一个数。分裂度量与原拉回度量若有不同，(61.5) 的差为恰当形式，乘闭 $\omega_{\mathrm{FS}}^{m-1}$ 后仍为外微分，所以积分比较也不依赖是否选出等距分裂。

</div>

[返回第六十一章习题](61_chern_connections_and_projective_first_curvature.md#习题)

## 第六十二章

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**62.1** 积分 (62.2) 得 $\log\det(I+tB)=p_1 t-\tfrac12p_2 t^2+\tfrac13p_3 t^3+O(t^4)$，常数项为零。将其取指数，二次项是
$c_2=(p_1^2-p_2)/2$，三次项是
$c_3=(p_1^3-3p_1 p_2+2p_3)/6$。
若 $B$ 的对角项为 $\beta_1,\beta_2$，则 $p_j=\beta_1^j+\beta_2^j$，这些偶次形式彼此交换。代入 $c_2$ 只剩两个交叉项除以二，即 $\beta_1\wedge\beta_2$；代入 $c_3$ 时各纯立方的系数 $1-3+2=0$，各混合项系数 $3-3=0$。因此 $c_3=0$，同秩二行列式的次数上界一致。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**62.2** $dR=dA\wedge A-A\wedge dA$，而 $A\wedge R-R\wedge A=A\wedge dA-dA\wedge A$，两个三重 $A$ 项互消，所以 $d_A R=0$。按协变外微分的 Leibniz 法则，
$d_A(K\wedge R)=(d_AK)\wedge R-K\wedge d_A R=(d_AK)\wedge R$。
中间的负号来自 $K$ 的次数一。取迹后，协变导数中的交换项因带次数的循环规则抵消，所以 $d\,\operatorname{tr}(K\wedge R)=\operatorname{tr}((d_AK)\wedge R)$。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**62.3** 标准度量的两份归一曲率分别为 $a\omega_{\mathrm{FS}}$ 和 $b\omega_{\mathrm{FS}}$，这个公式对负次数也成立，因为取对偶会使曲率符号反转。因此块对角行列式是
$(1+t a\omega_{\mathrm{FS}})(1+t b\omega_{\mathrm{FS}})$，给
$c_1=(a+b)\omega_{\mathrm{FS}}$、$c_2=ab\,\omega_{\mathrm{FS}}^2$。归一化 $\int_{\mathbb P^2}\omega_{\mathrm{FS}}^2=1$ 给所求积分 $ab$。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**62.4** $i\alpha\wedge i\alpha=0$，故 $R_s=si\,d\alpha$、$K=i\alpha$。对 $j=2$，(62.4) 的右侧为 $2d(i\alpha\wedge s i\,d\alpha)$，再乘归一因子 $(i/2\pi)^2=-1/(4\pi^2)$ 并在 $s\in[0,1]$ 积分，给
$$
              p_2(\nabla_1)-p_2(\nabla_0)
                         =d\left(\frac{\alpha\wedge d\alpha}{4\pi^2}\right).
$$
这里的 $p_2$ 是归一曲率平方的迹，不是行列式的二次系数。秩一时 $p_2=p_1^2$，$c_2=(p_1^2-p_2)/2=0$ 依旧成立。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**62.5** 令 $\beta_j=-(i/2\pi)\,dz_j\wedge d\bar z_j$。中项度量的两对角分量分别给归一曲率 $\beta_1,\beta_2$，故 $c_2=\beta_1\wedge\beta_2$ 是非零四形式。两端常值度量的曲率为零，因此两端第一 Chern 形式之积为零。这并不违背 Whitney 公式，因为令 $\lambda_1=-(i/2\pi)\,z_1 d\bar z_1$，则 $d\lambda_1=\beta_1$，而 $d\beta_2=0$，故差等于 $d(\lambda_1\wedge\beta_2)$，为恰当形式。

</div>

[返回第六十二章习题](62_chern_weil_forms_and_transgression.md#习题)

## 第六十三章

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**63.1** 在补集 $\log|f|^2=m\log|t|^2+\log|u|^2$，等式也作为局部可积函数成立。因 $u$ 局部有全纯对数，后一项是局部全纯函数实部的两倍，$\mathcal D$ 作用后为零。第一项给 $m[\{t=0\}]$，故公式成立。这里 $t$ 是一枚横坐标，归一计算只针对这张光滑超曲面，附带整数 $m$ 的消失重数。在一般奇异零集处，不一定能写成这种单一横坐标的幂乘单位，所给论证未覆盖那种情形。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**63.2** 以处处非零的 $s$ 作全局全纯标架，其平方范数 $b=\|s\|^2>0$ 是全局光滑函数。从 (61.4) 的线丛形式有
$c_1(M,h)=-\frac{i}{2\pi}\partial\bar\partial\log b$。
由于 $\bar\partial^2=0$，它等于 $d(-\frac{i}{2\pi}\bar\partial\log b)$。这给全局原形式；取其实部可得实原形式。反方向未从这一步得到。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**63.3** 令 $n=2$，在曲线的同调环中 (63.4) 一阶项给 $c_1(TC)=(3-d)h_C$。由 (63.3)，$\int_C h_C=d$，所以 $\int_C c_1(TC)=d(3-d)$。而 $K_C=(TC)^*$，线丛取对偶使第一 Chern 形式反号（度量范数平方取倒数），故 $\int_C c_1(K_C)=-\int_C c_1(TC)=d(d-3)$，与第五十七章按零极点计算的次数数值一致。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**63.4** 写 $h=h_X$。乘开
$$
              (1+5h+10h^2+10h^3)(1-5h+25h^2-125h^3)
$$
并忽略次数超过三的项，一次系数 $5-5=0$，二次系数 $10-25+25=10$，三次系数 $10-50+125-125=-40$。故 $c_1=0,\ c_2=10h^2,\ c_3=-40h^3$。由 $\int_X h^3=5$，两积分分别为 $50$ 和 $-200$。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**63.5** (63.5) 给 $c_1(TX)^2=(4-d)^2 h_X^2$，而 $\int_X h_X^2=d$，所以 $\int_X c_1(TX)^2=d(4-d)^2$。与第二陈数 $d(6-4d+d^2)$ 同时代入，$d=2$ 得 $(8,4)$，$d=3$ 得 $(3,9)$，$d=4$ 得 $(0,24)$。末项尤其表明第一陈类消失不使第二陈数跟着消失。

</div>

[返回第六十三章习题](63_hypersurface_chern_numbers_and_poincare_lelong.md#习题)

## 第六十四章

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**64.1** 设 $P=z_1z_2$，则 $(P_{z_1},P_{z_2})=(z_2,z_1)$。利用 $\partial_{z_j}\partial_{\bar z_k}|P|^2=P_{z_j}\overline{P_{z_k}}$，得到
$$
       (h_{j\bar k})=
         \begin{pmatrix}1+\lambda |z_2|^2 & \lambda z_2\bar z_1\\
                         \lambda z_1\bar z_2 & 1+\lambda |z_1|^2\end{pmatrix}.
$$
其在向量 $\xi$ 上给 $\|\xi\|^2+\lambda|z_2\xi_1+z_1\xi_2|^2>0$（$\xi\ne0$）。势产生的形式自动闭实，所以是 Kähler 的。矩阵在原点为单位矩阵，其余各项均为二次，故原点处所有一阶导数都为零，已经正规。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**64.2** 度量矩阵是 $e^{|z_1|^2}$ 乘单位矩阵，处处正定。直接微分，和 $dz_1\wedge d\bar z_1$ 作楔积的部分消掉，得到
$$
 d\omega=i e^{|z_1|^2}(\bar z_1\,dz_1+z_1\,d\bar z_1)
                       \wedge dz_2\wedge d\bar z_2 .
$$
两个三形式在坐标外代数中线性独立；在 $z_1\ne0$ 时读数非零。若在该点有全纯坐标使所有度量系数的一阶导数都为零，按 (64.1) 对形式微分将在点上给 $d\omega=0$，与无关坐标的非零读数矛盾。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**64.3** 复曲线的实维数是二，任何三形式都为零，故任何 Hermitian 度量的二形式自动闭。给定系数满足 $\partial_z h(0)=1$，(64.4) 可取 $z=w-w^2/2$，是局部合法变换。新系数为 $h(z(w))\,|1-w|^2$。其中前一因子为 $1+w+\bar w+O(|w|^2)$，后一因子为 $1-w-\bar w+O(|w|^2)$，一阶项抵消，新系数 $1+O(|w|^2)$。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**64.4** 我们写 $\omega_{\mathrm{FS}}=i\partial\bar\partial\phi$，因此 $\phi(z)=(2\pi)^{-1}\log(1+\sum_j|z_j|^2)$。取 $z=\sqrt{2\pi}\,w$，得 $\phi(w)=(2\pi)^{-1}\log(1+2\pi\sum_j|w_j|^2)=\sum_j|w_j|^2+O(|w|^4)$。展开中只有 $\sum_j|w_j|^2$ 的整数次幂，因而确实没有三次项；取 Levi 导数后，矩阵等于单位矩阵加二阶以上的项，满足正规条件。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**64.5** $d(F^*\omega)=F^*(d\omega)=0$，且全纯性使拉回仍为实 $(1,1)$ 型。在一点的 $(1,0)$ 向量 $\xi$ 上，相关 Hermitian 二次读数是 $h(dF\,\xi,dF\,\xi)$。若 $dF$ 单射，非零 $\xi$ 的这个值严格为正；若有非零向量在核中，读数为零，所以不能正定。由全纯映射的链式法则，拉回与 $\partial,\bar\partial$ 均交换，故局部是 $i\partial\bar\partial(\phi\circ F)$。

</div>

[返回第六十四章习题](64_kahler_potentials_and_normal_coordinates.md#习题)

## 第六十五章

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**65.1** $\Lambda=-i\bar I I$，故在 $1,dz,d\bar z$ 上均为零，而将 $dz\wedge d\bar z$ 送到 $-i$。在 $1,dz,d\bar z$ 这三个输入上，$[\Lambda,E]$ 的值依次是 $0,0,-i$，因为只有输入 $d\bar z$ 时 $E$ 给 $dz\wedge d\bar z$；这与 $-i\bar I$ 相同。$[\Lambda,\bar E]$ 的值依次是 $0,i,0$，中间一项由 $\bar E(dz)=-dz\wedge d\bar z$ 得到，恰与 $iI$ 相同。在最高次基向量上两个交换子还分别给 $i\,dz$ 与 $i\,d\bar z$，也同对应的收缩行为一致。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**65.2** 将 $L,\Lambda$ 分成各指标的一对算子 $L_j=iE_j\bar E_j$、$\Lambda_j=-i\bar I_j I_j$。不同指标的两个算子交换，因为相应奇算子分别移动两次，得到总正号，所以只需算同指标的普通交换子。一个单项式若两因子都没有，$L_j$ 插入两因子再由 $\Lambda_j$ 取掉，给原式，另一顺序为零；若只含其一，两种顺序都为零；若两因子都含，则先收缩再补回得原式，先楔后收则为零，交换子是负号。故第 $j$ 项贡献 $1-s_j$，其中 $s_j$ 是这一对的占用数。所有 $s_j$ 之和为 $p+q$，相加即 $n-p-q$。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**65.3** 对函数，$\bar\partial^*$ 从零次降到负次因而为零。由 (65.3) 得
$\Delta_{\bar\partial}f=\bar\partial^*\bar\partial f=-\sum_j\partial_{z_j}\partial_{\bar z_j}f=-\tfrac14\Delta_{\mathrm{Eucl}}f$。
另一方面实度量为 $2$ 倍 Euclidean 度量，其逆度量是 $1/2$ 倍且体积密度常数，故 $d^*df=-\tfrac12\Delta_{\mathrm{Eucl}}f$，也与 (65.5) 相符。给定 $f=\sum|z_j|^2$ 有 $\Delta_{\mathrm{Eucl}}f=4n$，所以两结果分别为 $-n,-2n$。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**65.4** 全纯 $p$ 形式 $\alpha$ 满足 $\bar\partial\alpha=0$，而它的类型是 $(p,0)$，故 $\bar\partial^*\alpha=0$（目标的反全纯次数为 $-1$）。由 (65.5) 得 $\Delta_d\alpha=0$。紧致无边界保证积分分部无边界项，所以 $0=\langle\Delta_d\alpha,\alpha\rangle=\|d\alpha\|^2+\|d^*\alpha\|^2$，两者均零。若 $\alpha=d\beta$，则 $\|\alpha\|^2=\langle d\beta,\alpha\rangle=\langle\beta,d^*\alpha\rangle=0$，所以 $\alpha=0$。在零次没有可取的负次数 $\beta$，非零的零次闭形式也不可能恰当。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**65.5** 写 $\alpha=\alpha^{2,0}+\alpha^{1,1}+\alpha^{0,2}$。$\Delta_{\bar\partial}$ 保持类型，由 (65.5) $\Delta_d$ 也如此，所以三项的 Laplace 值分别为零。紧致无边界上，$\Delta_{\bar\partial}\alpha^{2,0}=0$ 蕴含 $\bar\partial\alpha^{2,0}=0$，故其全纯坐标系数是全纯函数。复共轭交换 $(p,q)$ 类型，因 $\bar\alpha=\alpha$，按类型分解的唯一性，$\alpha^{0,2}=\overline{\alpha^{2,0}}$，而 $\overline{\alpha^{1,1}}=\alpha^{1,1}$。这里只分解了已经给定的调和形式。

</div>

[返回第六十五章习题](65_kahler_identities_and_laplacians.md#习题)

## 第六十六章

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

**66.1** 由 $d^2=0$ 可展开得 $d\Delta_d=\Delta_d d$（在不同次数使用对应的算子）。调和形式闭，所以
$\Delta_d(dG_k\alpha)=d(\alpha-\mathsf H_k\alpha)=d\alpha$。
此外 $dG_k\alpha$ 属于 $d$ 的像，正交于所有调和形式。另一候选 $G_{k+1}d\alpha$ 由定义正交于调和空间，且 $d\alpha$ 也是恰当形式，从而 $\mathsf H_{k+1}d\alpha=0$，满足同一个方程。当右端给定时，正交于核的解唯一，因此两者相等。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

**66.2** (66.3) 中 $k=3$ 时可能的型为 $(3,0),(2,1),(1,2),(0,3)$，而共轭将第一与第四、第二与第三配对，故 $10=2(2+h^{2,1})$，得 $h^{2,1}=3$。一般紧致复流形没有已知的 Kähler 度量假设，(65.5) 不可照用，因而不能据此把 de Rham 群按这些 Dolbeault 群相加，也不能据此将其维数按共轭配对。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

**66.3** $H^1_{\mathrm{dR}}(C,\mathbb C)$ 的调和代表分为 $(1,0)$ 与 $(0,1)$，分别对应全纯一形式及其共轭，两组各有 $g_{\mathrm{an}}=(d-1)(d-2)/2$ 维。故 $b_1=(d-1)(d-2)$，对 $d=1,2,3,4$ 依次是 $0,0,2,6$。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

**66.4** 原来的平直坐标余切基在平移下不变，因而给 $T$ 的全局常标架。对应的 Laplace 算子逐坐标系数作用为同一标量的平坦 Laplace 算子。若形式调和，每个系数就是紧致连通环面上的调和函数；对该函数积分分部有微分的 $L^2$ 范数为零，故系数常数。反之常系数都调和。纯型常系数可独立选出 $p$ 枚 $dz_j$ 与 $q$ 枚 $d\bar z_j$，故 $h^{p,q}=\binom{2}{p}\binom{2}{q}$（超范围为零）。相应 $b_1=2+2=4$，$b_2=1+4+1=6$。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

**66.5** $\omega^n$ 是复定向下的 $n!$ 倍度量体积，积分严格正。若 $j>0$ 且 $\omega^j=d\gamma$，因 $\omega$ 闭，就有 $\omega^n=d(\gamma\wedge\omega^{n-j})$，其积分为零，矛盾。$j=0$ 对应非零常数类。要直接看 Dolbeault 群也非零，若 $\omega^j=\bar\partial\beta$，将 $\beta$ 取为 $(j,j-1)$ 型；$\beta\wedge\omega^{n-j}$ 为 $(n,n-1)$ 型，故 $\partial$ 项因全纯次数超过 $n$ 为零，此时同样得到 $\omega^n=d(\beta\wedge\omega^{n-j})$ 的矛盾。于是各 $(j,j)$ 至少有一维。

</div>

[返回第六十六章习题](66_hodge_decomposition_and_harmonic_representatives.md#习题)

## 第六十七章

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

**67.1** 这里 $n=3,k=1$，所以 (67.3) 的系数 $j(n-k-j+1)=j(3-j)$。于是 $\Lambda Lu=2u$、$\Lambda L^2u=2Lu$、$\Lambda L^3u=0$。由 (67.4)，$\|Lu\|^2=2$、$\|L^2u\|^2=2\cdot2=4$，再上一步范数平方为零，故 $L^3u=0$。最后的非零项 $L^2u$ 在次数 $1+4=5$。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

**67.2** 连通时调和函数只有常数，故 $L\mathcal H^0=\mathbb C\omega$，分解 $\mathcal H^2=P^2\oplus L\mathcal H^0$ 给第一结论。写 $\alpha=v+a\omega$ 且 $v\in P^2$。此时 $n=k=2$，(67.4) 给 $Lv=0$，所以
$\int_Y\alpha\wedge\omega=a\int_Y\omega^2$。
后者的系数积分严格为正，所以此积分为零充要于 $a=0$，即原始。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

**67.3** 两形式均为常系数，故按平坦计算是调和的。第一形式不含反全纯因子，成对收缩给 $\Lambda(dz_1\wedge dz_2)=0$。令 $\omega_j=i dz_j\wedge d\bar z_j$。各 $\Lambda\omega_j=1$，所以 $\Lambda(\omega_1-\omega_2)=0$。$(dz_1\wedge dz_2)\wedge(\omega_1+\omega_2)$ 的每一项都重复一个 $dz_j$，故为零；$(\omega_1-\omega_2)\wedge(\omega_1+\omega_2)=0$，因为 $\omega_j^2=0$ 且两个二形式彼此交换。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

**67.4** $k<n$ 时，(67.2) 给 $\|L\alpha\|^2\ge (n-k)\|\alpha\|^2$，所以 $L:\mathcal H^k\to\mathcal H^{k+2}$ 单射。调和空间的维数是 $b_k$，故 $b_k\le b_{k+2}$。同时 $L$ 由 $(1,1)$ 形式楔乘，将调和 $(p,q)$ 形式送到调和 $(p+1,q+1)$ 形式；当 $p+q<n$ 同一个下界仍给单射，维数即 $h^{p,q}\le h^{p+1,q+1}$。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

**67.5** 写原始分解 $\alpha=\sum_j L^j v_j$，其中 $v_j\in P^{k-2j}$。$v_0$ 的链从 $k$ 次起，至多能升 $n-k$ 次，所以被 $L^{n-k+1}$ 杀掉。若 $j\ge1$，对应链最多可升 $n-(k-2j)=n-k+2j$ 次；取幂后指数为 $n-k+j+1$，不超过该上界。由 (67.4)，只要 $v_j\ne0$，这一项就仍非零。取幂后的各项落在不同原始次数对应的链格，已证明这些格彼此正交，因此不能抵消。零核就只剩 $v_0$ 的原始空间；在 $k=0,1$ 时本来就只有 $j=0$，结论仍成立（目标次数越出范围按零空间）。

</div>

[返回第六十七章习题](67_primitive_forms_and_hard_lefschetz.md#习题)

## 第六十八章

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

**68.1** 由 $dz=dx+i\,dy$、$d\bar z=dx-i\,dy$ 和 Wirtinger 导数，
$$
         d^c f=i(\bar\partial f-\partial f)=-f_y\,dx+f_x\,dy,
             \qquad dd^cf=(f_{xx}+f_{yy})\,dx\wedge dy .
$$
取 $f=x^2+y^2$ 时后一式为 $4\,dx\wedge dy$。另一方面 $\partial\bar\partial f=dz\wedge d\bar z$，而 $dz\wedge d\bar z=-2i\,dx\wedge dy$，故 $2i\partial\bar\partial f$ 也给 $4\,dx\wedge dy$。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

**68.2** 由于类型固定且 $d\alpha=0$，两种类型的微分分量各自为零，即 $\partial\alpha=\bar\partial\alpha=0$。$\bar\partial$-恰当使其正交于调和形式，所以由 (68.3) 它是 $\partial\bar\partial$ 的像，所需原形式型为 $(-1,q-1)$，指数为负只能是零。等价地，$G_{\bar\partial}\alpha$ 仍没有任何全纯因子，收缩 $\Lambda$ 将其消灭，公式 (68.3) 直接给 $\alpha=0$。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

**68.3** $0\le t\le1$ 时，$\omega_t=(1-t)\omega_0+t\omega_1$ 是正定 Hermitian 二次型的凸组合，仍正定。它是实闭的 $(1,1)$ 形式，且与 $\omega_0$ 相差 $t\,dd^c\phi/2$，故同一 de Rham 类。$t>1$ 时这就不再是凸组合。比如选局部坐标球和光滑截断，在中心附近取 $\phi=-\varepsilon\sum_j|z_j|^2$，并使它在球外为零；当 $\varepsilon>0$ 足够小时，扰动在紧流形上相对 $\omega_0$ 一致小，$\omega_1$ 仍正定。中心点却有一个固定的负定修正，当 $t$ 足够大时破坏正定性。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

**68.4** 必要性由 Stokes，因为 $dd^c u=d(d^cu)$。为构造解，在局部写 $\omega=2h\,dx\wedge dy$，$g=2h(dx^2+dy^2)$；实标量 Laplace 的体积密度与逆度量相乘抵消 $2h$，故这里的非负 $\Delta_d u=-(2h)^{-1}(u_{xx}+u_{yy})$。由练习 68.1，$dd^c u=-(\Delta_d u)\omega$。连通紧曲线上标量调和空间只有常数，零均值条件正是 $f$ 与它正交，因此 $u=-G_0 f$ 满足 $\Delta_d u=-f$，给所需解。该解为实，因为方程和正交条件在复共轭下不变，在核的正交补中解唯一。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

**68.5** 将两份形式相减得 $\eta$，它 $d$-恰当且为 $d$-闭纯型，因此 $\eta$ 同时 $\partial,\bar\partial$ 闭。定理 68.1 给 $\eta=\partial\bar\partial\beta$，于是 $\eta=\bar\partial(-\partial\beta)$，两个 Dolbeault 类相同。若 $p=0$ 或 $q=0$，$\beta$ 所需的 $(p-1,q-1)$ 型不存在，故差形式本身为零：这时连两个原代表都必一致。

</div>

[返回第六十八章习题](68_ddc_lemma_and_global_kahler_potentials.md#习题)

## 第六十九章

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

**69.1** 记 $\beta'=\beta+d^c v$，则它仍 $d^c$ 闭。两个积之差为 $d^c u\wedge\beta'+\alpha\wedge d^c v$。由分次 Leibniz 法则，且 $d^c\beta'=d^c\alpha=0$，差值正是
$$
                      d^c\!\left(u\wedge\beta'+(-1)^{|\alpha|}\alpha\wedge v\right).
$$
所以两个积的 $d^c$ 类相同。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

**69.2** $B^\bullet=\ker d^c$ 是含单位、对楔积封闭的分次子代数，且 $d^c d=-dd^c$ 使 $d$ 把它送到自己；所以包含箭头保乘法与微分。投影保分次和乘法，因为 $C$ 的乘法由 $d^c$-闭代表相乘定义；由于目标微分为零，还必须有 $\pi(db)=0$。仅知 $B$ 对 $d$ 不变只说明 $db$ 是 $d^c$-闭，尚未说明它是 $d^c$-边界。此处关键一步是 $db\in\operatorname{im}d\cap\ker d^c$ 后用 (68.4) 写 $db=dd^c u=-d^c du$。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

**69.3** 平坦度量下，复环面的常系数实形式在平移商上定义，且闭并对楔积封闭；它们作为零微分的分次代数包含进全体实形式。按练习 66.4 的逐系数论证（任意维相同），调和形式都是常系数，常系数形式也都调和。由唯一调和代表，每个实 de Rham 类恰对应一份常系数实形式，故包含是拟同构，且这个常系数代数本身就是带零微分的上同调环。一般紧致 Kähler 流形上不能假定调和形式的楔积仍调和，因此没有这条直接的代数包含证明。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

**69.4** 写 $i\eta\wedge\bar\eta=f\,\mathrm{vol}$。第五十七章保证 $\eta$ 处处全纯且有重数合计为四的零点，又不恒为零，因此 $f$ 是有零点且并非恒零的实光滑函数，特别非常数。若该顶形式调和，它就正交于恰当二形式。取实一形式 $\beta=*df$ 使 $df\wedge\beta=|df|^2\mathrm{vol}$，分部积分给
$$
              \langle f\,\mathrm{vol},d\beta\rangle
                 =\int_C f\,d\beta=-\int_C df\wedge\beta
                 =-\int_C|df|^2\mathrm{vol}<0 .
$$
矛盾。因此最终这份楔积不调和，尽管 $\eta,\bar\eta$ 各自调和；调和空间在此例中确实不对积封闭。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

**69.5** 两个所需包含是
$\operatorname{im}\partial\cap\ker\bar\partial\subseteq\operatorname{im}(\partial\bar\partial)$
及
$\ker\partial\cap\operatorname{im}\bar\partial\subseteq\operatorname{im}(\partial\bar\partial)$，由定理 68.1 逐型给出。对向左的包含箭头：若 $\bar\partial\alpha=0$，第一包含给 $\partial\alpha=\partial\bar\partial u$，因此 $\alpha-\bar\partial u$ 是同一个 $\bar\partial$ 类的 $\partial$-闭代表。若 $\alpha\in\ker\partial$ 且 $\bar\partial$-恰当，第二包含给 $\alpha=\partial\bar\partial u=\bar\partial(-\partial u)$，这里 $-\partial u\in B'$，故是内部的边界。

对向右的投影，第二包含先说明 $\bar\partial b$ 对 $b\in B'$ 是 $\partial$-边界，故 $\pi$ 保微分。给 $\partial$-闭的 $\alpha$，同一包含给 $\bar\partial\alpha=\partial\bar\partial u$，所以 $\alpha+\partial u$ 双闭且不改 $\partial$ 类，证满射。若双闭形式是 $\partial$-边界，则用第一包含写成 $\bar\partial(-\partial u)$，故它在 $B'$ 内也是边界，证单射。两箭头都以闭代表的楔乘保分次乘法。

</div>

[返回第六十九章习题](69_formality_of_compact_kahler_manifolds.md#习题)

## 第七十章

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

**70.1** 重叠时 $w\ne0$，由 $y=tw=s,\ x=t=sv$ 得 $s=tw,\ v=1/w$，逆变换为 $t=sv,\ w=1/v$。沿例外曲线 $t=0$ 有 $ds=w\,dt$，所以以第 $x$ 图的法坐标写出的法向系数 $a_t$，在第 $y$ 图改写为 $a_s=w a_t$。重言线的局部标架分别为 $(1,w)$ 与 $(v,1)$，前者为后者的 $w$ 倍；同一个向量的系数正按 $a_s=w a_t$ 变换。因此法丛为 $\mathcal O(-1)$，不是其对偶。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

**70.2** 对充分小的 $\tau$，$\gamma(\tau)/\tau^m$ 延伸成非零全纯向量，在零处为 $a$。令提升为
$$
           \widetilde\gamma(\tau)
                  =\bigl(\gamma(\tau),[\gamma(\tau)/\tau^m]\bigr).
$$
它在方向投影中全纯，并满足共线方程；在 $\tau\ne0$ 时方向唯一，故任何连续提升在零处也只能取同一个极限。交点是 $(0,[a])$。取 $a_i\ne0$ 的图，例外局部方程 $t_i$ 拉回为 $\gamma_i(\tau)=\tau^m(a_i+O(\tau))$，括号为单位，所以消失阶为 $m$。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

**70.3** 在给定图中，$\Phi(t,tw)=(t,tw+t^2)=(t,t(w+t))$。故提升的图坐标为 $(t,w)\mapsto(t,w+t)$，其逆为 $(t,w')\mapsto(t,w'-t)$，在 $t=0$ 上固定每个方向。$D\Phi(0)$ 是恒等矩阵，射影作用也固定每个方向，和 (70.6) 一致；图外的唯一剩余方向同样由该公式或连续性固定。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

**70.4** 对两条不同复直线选非零向量 $a,b$ 作为方向。沿 $t a$ 和 $t b$ 趋零时，方向映射分别恒为 $[a]$ 与 $[b]$，这两个极限不同，所以没有一个值可作连续延伸。投影在 $z\ne0$ 上的逆为 $z\mapsto(z,[z])$。若该逆可连续延伸，合成到射影因子的投影便会给上述方向映射的连续延伸，矛盾。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

**70.5** 在 $z\in V\setminus\{0\}$ 时必有 $[u]=[z]\in\mathbb P(V)$，所以闭包包含在闭集
$\{(z,[u]):z\in V,\ [u]\in\mathbb P(V),\ z\in\mathbb C u\}$
中。反过来对其中任意 $(0,[u])$，取 $t u\in V\setminus\{0\}$ 趋零，即可逼近它；非零底点早已在原来图像中。故这就是闭包，和 $E$ 交于 $\{0\}\times\mathbb P(V)$。共线构造恰为 $V$ 自身在零点的爆破；当 $m=1$ 时 $\mathbb P(V)$ 只有一个方向，爆破同构于 $V$。

</div>

[返回第七十章习题](70_blowing_up_a_smooth_point.md#习题)

## 第七十一章

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

**71.1** 三个微分为 $w_1dt+t\,dw_1,\ dt,\ w_3dt+t\,dw_3$。楔积时含第二次 $dt$ 的项都为零，留下 $t^2\,dw_1\wedge dt\wedge dw_3=-t^2 dt\wedge dw_1\wedge dw_3$。在复曲面情形 $n=2$，由 (71.2)，$K_{\widetilde X}|_E=(\pi^*K_X)|_E\otimes\mathcal O(E)|_E$。前一项是将 $K_{X,p}$ 这个固定的一维向量空间拉回到 $E$，故为平凡线丛；后一项是法丛 $\mathcal O(-1)$。因此限制的次数为 $-1$。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

**71.2** 第一图 $f=t^2 w$，去掉例外因子后严格变换 $w=0$；第二图 $f=s^2 v$，严格变换 $v=0$。它们分别在 $t=0,w=0$ 和 $s=0,v=0$ 处交例外曲线，对应方向 $[1:0]$ 和 $[0:1]$，不是同一点。两图中严格变换与例外曲线分别由不同坐标为零给出，微分线性独立，所以两处都横交。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

**71.3** 代 $w=s,t=sv$，曲线旧方程 $w^2-t=s(s-v)$，故严格变换是 $v=s$。旧例外方程 $t=sv$ 的严格变换是 $v=0$，新例外是 $s=0$。三条线两两方向不同，但都经过同一个点；在复曲面中局部坐标轴最多两条，故还不是坐标轴的并。再爆破这个点，用 $s=a,v=a b$ 图，第三条例外为 $a=0$，原来 $v=0$ 和 $v=s$ 的严格变换为 $b=0$ 和 $b=1$，分别与 $a=0$ 横交。另一图用 $v=c,s=c d$，原来 $s=0$ 的严格变换为 $d=0$，与 $c=0$ 横交。三个交点的方向分别为 $[1:0],[1:1],[0:1]$，因而分开；每个新交点只有两张横截的曲线。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

**71.4** 首个非零齐次项为三次 $(y^2-x^2)(y-2x)$，故 $m=3$。在 $x=t,y=tw$ 图有
$f=t^3[(w^2-1)(w-2)+t]$。
方向 $x=0$ 不在齐次首项的零集（代 $x=0,y=1$ 得 $1$），所以全部交点是 $t=0,w=-1,1,2$。三个 $w$ 根均简单，严格变换方程对 $w$ 的偏导在各交点非零；隐函数定理让 $t$ 在变换曲线上作局部坐标。因此三处都光滑且与 $t=0$ 横交。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

**71.5** 取 $x=t,y=tw$ 或另一方向图，(71.1) 分子为一个单位乘 $t\,dt\wedge dw$。而 $f^a\circ\pi=t^{am}g^a$，题设避开严格变换方向就是 $g$ 沿例外曲线在所考察点不消失。因此拉回的阶为 $1-am$；为零表示该点的顶形式既不消失也无极点，若负则其相反数为极点阶。对尖点 $m=2$，$a=1$，阶为 $-1$，故一般例外方向是一阶极点。

</div>

[返回第七十一章习题](71_strict_transforms_and_canonical_discrepancy.md#习题)

## 第七十二章

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

**72.1** $dx=dt,\ dy=w\,dt+t\,dw$，故在 $t=0$ 处
$$
       \pi^*\omega_0+\epsilon q^*\omega_{\mathrm{FS}}
         =\frac{i}{2\pi}\left((1+|w|^2)\,dt\wedge d\bar t
                  +\frac{\epsilon}{(1+|w|^2)^2}\,dw\wedge d\bar w\right).
$$
两系数都严格正，故例外除子的该图上正定；另一张图计算相同（交换 $x,y$）。在例外除子外 $\pi$ 是局部同构，故 $\pi^*\omega_0$ 正定，$q^*\omega_{\mathrm{FS}}$ 半正定，两者之和仍正定。这就覆盖了整个点爆破模型。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

**72.2** 每图上 $\|\pi(\cdot)\|^2=|t_i|^2\|\sigma_i(w)\|^2$。第一项的对数可积，由第六十三章的横向公式，$\mathcal D\log|t_i|^2=[E]$；第二项的对数光滑，$\mathcal D\log\|\sigma_i(w)\|^2=q^*\omega_{\mathrm{FS}}$。所以全式为 $[E]+q^*\omega_{\mathrm{FS}}$。$[E]$ 支撑完全在 $E$ 上，在补集看不到；但它是对数势的全局分布微分的一部分，不能在流的等式中省去。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

**72.3** 令 $\chi_1,\chi_2$ 是两种截断，$(\chi_1-\chi_2)\log\|z\|^2$ 在零点附近恒为零，故可以光滑延伸过去，且坐标球外也按零延伸成全局光滑函数。拉回到爆破后仍光滑。补集上 $\eta_1-\eta_2=\mathcal D\pi^*((\chi_1-\chi_2)\log\|z\|^2)$，因为两侧光滑，等式跨 $E$ 也成立。该右侧是全局外微分，故两个修正的 de Rham 类相同。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

**72.4** 令 $\pi$ 为两点爆破的投影，例外除子为 $E_1,E_2$，$e_j=c_1(\mathcal O(E_j))$。两块修正支持不相交，正定性可以分别控制；对充分小正数 $\epsilon_1,\epsilon_2$，所得类为 $\pi^*[\omega]-\epsilon_1e_1-\epsilon_2e_2$。$\pi^*\omega$ 限制到两个例外除子皆零。每个 $E_j$ 上只有属于自己坐标球的修正留下 $\epsilon_j\omega_{\mathrm{FS}}$，所以相应积分为 $\epsilon_j^{n-1}$，两个值独立选择。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

**72.5** 因 $n\ge2$，可选一条 $\ell\simeq\mathbb P^1\subset E$。投影将 $\ell$ 压成一点，故 $\pi^*[\omega]$ 在其上的积分为零。另一方面 $e|_E=-[\omega_{\mathrm{FS}}]$，在 $\ell$ 上的积分为 $-1$。于是候选类在该曲线上的积分等于 $-\epsilon\le0$；Kähler 形式限制到复曲线上必须为正面积形式，其积分严格为正，矛盾。同一个理由也排除了 $\epsilon=0$ 的纯拉回类。

</div>

[返回第七十二章习题](72_kahler_metrics_on_point_blowups.md#习题)

## 第七十三章

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

**73.1** 投影在例外除子之外同构，所以 $\int h^2=\int_{\mathbb P^2}\omega_{\mathrm{FS}}^2=1$；另有 $\int he=0$ 与 $\int e^2=-1$ 由 (73.2)。由于 $c_1(K_{\mathbb P^2})=-3[\omega_{\mathrm{FS}}]$，(71.2) 给爆破后典范类 $-3h+e$，其自积的积分为 $9\cdot1-6\cdot0-1=8$。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

**73.2** 爆破前 $C\cdot D=1$。爆破交点时两条线的重数均 $1$，(73.5) 给 $1-1=0$。只在 $C$ 上时两重数 $1,0$，交数仍 $1$；不在任一条线时两重数 $0,0$，也是 $1$。只有第一种失去原交点：两条线在交点有不同方向，严格变换分别与例外曲线在不同点相交。后两种原交点都没有被爆破，投影在那附近是同构，原交点保留。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

**73.3** 记 $h=\pi^*[\omega_{\mathrm{FS}}]$。有 $\int h^3=1$，两个混合三次积都为零，$\int e^3=1$。典范类为 $-4h+2e$，三次积分为 $(-4)^3+2^3=-56$；切丛的第一 Chern 类是其相反，三次积分为 $56$。修正后的 Kähler 类为 $h-\epsilon e$，在其成立范围内三次积分为 $1-\epsilon^3$。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

**73.4** 不同点的例外曲线不交，因此 $\mathcal O(E_j)$ 的规范截面在 $E_i$ 上处处非零（$i\ne j$）；该线丛限制为平凡，$e_j|_{E_i}=0$。由 (73.1)，$\int e_i e_j=\int_{E_i}e_j|_{E_i}=0$。每处局部给 $c_1(K_{\widetilde X})=\pi^*c_1(K_X)+\sum_i e_i$，各 $\int e_i^2=-1$，和拉回类的混合积分也为零，所以 $K_{\widetilde X}^2=K_X^2-r$。若 $C,D$ 在第 $i$ 个爆破点的消失重数为 $m_{C,i},m_{D,i}$，严格变换分别从各自的拉回类减去 $\sum_i m_{C,i}e_i,\ \sum_i m_{D,i}e_i$。相乘只留下同指标项，故
$\widetilde C\cdot\widetilde D=C\cdot D-\sum_i m_{C,i}m_{D,i}$。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

**73.5** 在 $E$ 上候选类的积分为 $\epsilon$，故 $\epsilon>0$ 必要。若 $C$ 是一条过 $p$ 的直线，其严格变换的类为 $h-e$，所以候选类在 $\widetilde C$ 上的积分为 $\int (h-\epsilon e)(h-e)=1-\epsilon$，也须严格正，故 $\epsilon<1$。

图像模型在 $Z_0\ne0$ 的邻域是点爆破的共线模型，远离 $p$ 是方向映射的图像；所以它就是这次爆破。记第二投影为 $q$。方向坐标 $v$ 给 $q^*\mathcal O_{\mathbb P^1}(1)$ 的截面，其零集是 $q^{-1}([1:0])$，即 $Z_2=0$ 这条直线的严格变换。在 $u\ne0$ 的爆破图中 $v/u$ 是方向坐标，沿这条严格变换简单消失；远离 $p$ 则 $Z_1\ne0$，同一系数是 $Z_2/Z_1$，也简单消失。因此
$q^*[\omega_{\mathrm{FS},\mathbb P^1}]=h-e$。
若 $0<\epsilon<1$，取
$$
             (1-\epsilon)\pi^*\omega_{\mathrm{FS},\mathbb P^2}
                        +\epsilon q^*\omega_{\mathrm{FS},\mathbb P^1}.
$$
两项闭且半正，图像模型嵌入两个射影空间的乘积，两个投影的微分不会同时杀掉非零切向量，所以这个正系数组合正定。它的类是 $(1-\epsilon)h+\epsilon(h-e)=h-\epsilon e$，证充分性。

</div>

[返回第七十三章习题](73_exceptional_intersections_and_blowup_volumes.md#习题)

## 第七十四章

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

**74.1** 删去 $p=[1:0]$ 得同胚于 $\mathbb C$ 的 $U$，取 $p$ 的小盘 $V$；两块都可缩，而重叠 $W=U\cap V$ 收缩到圆周。于是 $H^0(U)\oplus H^0(V)\to H^0(W)$ 是 $(a,b)\mapsto b-a$ 的满射，连接到 $H^1(\mathbb P^1)$ 的箭头为零。再因 $H^1(U)\oplus H^1(V)=0$，得 $H^1(\mathbb P^1)=0$。下一段是 $0\to H^1(W)\to H^2(\mathbb P^1)\to0$，所以 $H^2(\mathbb P^1)\simeq\mathbb R$。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

**74.2** $\mathbb P^3$ 的基为 $1,H_3,H_3^2,H_3^3$，爆破按 (74.4) 添 $e,e^2$，故基为 $1$（零次），$h,e$（二次），$h^2,e^2$（四次），$h^3$（六次）。混合积 $he=0$；由 (74.5) $e^3=(-1)^2 h^3=h^3$，因为 $H_3^3$ 积分归一为一。因此商代数映到该环。在商代数中混合单项式都零，$h^4=h e^3=0$、$e^4=e h^3=0$，且 $e^3$ 可还原为 $h^3$，所列六个向量张成商。它们的像已是上同调基，映射既满又单。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

**74.3** 互异点可逐次爆破，每次仍处于光滑点且在此前例外除子之外。按 (74.4)，每次在 $2,4,\ldots,2n-2$ 次各添一维，$r$ 次就是各添 $r$ 维。较早的例外除子类在后来爆破时直接拉回：其定义截面在新的中心不为零，拉回并不增加新的零除子。所以若 $i<j$，$e_i e_j$ 是一次点爆破中新例外类乘正次数拉回类，按第 74.3 节为零，后续再拉回仍为零。反序由乘积交换性同理。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

**74.4** (74.4) 增加的独立类正好 $e,e^2,\ldots,e^{n-1}$。每个均为偶次数，在 Euler 交替和中的符号都是 $+1$，其余各阶维数不变。所以 $\chi_{\mathrm{dR}}(\widetilde X)-\chi_{\mathrm{dR}}(X)=n-1$。复曲面增加 $1$，复三维流形增加 $2$。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

**74.5** 二项展开中同时含 $e$ 和正次拉回类的项均为零；纯拉回项为 $\pi^*(a^n)$，纯例外项由 (74.5) 为 $\lambda^n(-1)^{n-1}\pi^*\tau_X$。所以
$$
                    (\pi^*a+\lambda e)^n
                    =\pi^*\!\left(a^n+(-1)^{n-1}\lambda^n\tau_X\right).
$$
这是任意 de Rham 类的乘法关系，只用限制、乘积与定向积分，不用正定代表的存在。只有把积分进一步解释为 Kähler 体积时才需要正定性。

</div>

[返回第七十四章习题](74_de_rham_cohomology_ring_of_a_point_blowup.md#习题)

## 第七十五章

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

**75.1** $\mathbb P^2$ 的零、二、四次 Betti 数都是 $1$，奇次为零；其二次生成类 $H$ 为 $(1,1)$ 型，四次生成类 $H^2$ 为 $(2,2)$ 型。由 Hodge 分解，爆破前只有 $h^{0,0}=h^{1,1}=h^{2,2}=1$ 非零。复曲面每爆破一处只在 $1\le j\le n-1$ 中的 $j=1$ 增加一个类，所以爆破 $r$ 点后 $h^{0,0}=h^{2,2}=1,\ h^{1,1}=r+1$，其余为零。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

**75.2** 平坦复二维环面的常系数计算给 $h^{1,1}=4,\ h^{2,0}=1,\ h^{1,0}=2$，并且 $h^{0,2}=1$。一次点爆破只增加一份 $(1,1)$ 型类 $e=c_1(\mathcal O(E))$。故新数为 $h^{1,1}=5,\ h^{2,0}=1,\ h^{1,0}=2$，且 $b_2=1+5+1=7$。除了新增的例外类，其余这些分量均由原环面拉回。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

**75.3** 伴随公式给 $K_S\simeq\mathcal O(0)|_S$，故取一份处处非零的全纯顶形式 $\theta$。曲面连通且只有常数全纯函数，所以 $H^0(S,K_S^{\otimes r})=\mathbb C\,\theta^{\otimes r}$；由 (75.2)，爆破后的维数仍为 $1$。原截面在爆破点不消失，且 $\dim_{\mathbb C}S=2$，故 (75.2) 的 Jacobian 给消失阶 $r(2-1)=r$；局部剩余因子是单位，所以处处恰为 $r$。任何非零截面都会沿 $E$ 消失，无法全局处处非零。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

**75.4** 在 (75.1) 中唯一新增的型满足 $p=q=j\ge1$，所以 $p=0$ 的一整排都没变；因此 $a(\widetilde X)=a(X)$。相反，de Rham Euler 数还计算每个新增的 $(j,j)$ 类，其总次数 $2j$ 为偶，使交替和增加 $1$，共有 $n-1$ 项。故 $\chi_{\mathrm{dR}}(\widetilde X)-\chi_{\mathrm{dR}}(X)=n-1$。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

**75.5** 原空间 $K_{\mathbb P^2}^{-r}\simeq\mathcal O(3r)$ 的全局截面是 $3r$ 次三元齐次多项式，维数 $\binom{3r+2}{2}$。爆破条件在复维二是 $f$ 于 $p$ 至少消失 $r$ 阶，即在 $Z_0=1$ 图中所有 $z_1^a z_2^b$ 且 $a+b<r$ 的系数为零。对任意这些 $(a,b)$，单独取齐次式 $Z_0^{3r-a-b}Z_1^a Z_2^b$ 可使对应系数为 $1$ 而其他要求的系数为零，所以条件独立。共有 $\sum_{j=0}^{r-1}(j+1)=\binom{r+1}{2}$ 条，故维数
$$
              \binom{3r+2}{2}-\binom{r+1}{2}=(2r+1)^2 .
$$
$r=1,2$ 时分别为 $9,25$。

</div>

[返回第七十五章习题](75_hodge_numbers_and_canonical_sections_under_blowup.md#习题)

## 第七十六章

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

**76.1** $\phi_{1/5}(1/2)=(1/2-1/5)/(1-1/10)=1/3$，故距离为 $\operatorname{arctanh}(1/3)=\tfrac12\log2$。沿实线段的长度为
$$
       \int_{1/5}^{1/2}\frac{ds}{1-s^2}
           =\operatorname{arctanh}(1/2)-\operatorname{arctanh}(1/5)
           =\tfrac12\log(3/(3/2))
           =\tfrac12\log2 .
$$
(76.1) 是由所有路径长度的下确界得到的，因这条线段恰达到它，所以长度最短。也可以用 $\phi_{1/5}$ 将该线段保长地送成从零到 $1/3$ 的径向线段。

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

**76.2** 设固定点为 $a\ne b$，将 $g$ 共轭成 $h=\phi_a\circ g\circ\phi_a^{-1}$，则 $h$ 固定零及非零点 $w=\phi_a(b)$。于是 $|h(w)|=|w|$ 在 Schwarz 引理的模长估计中取等号，$h(\zeta)/\zeta$ 在该内点达到最大模一。由最大模原理它是常数，且在 $w$ 的值为 $1$，所以 $h(\zeta)=\zeta$，共轭回去得到 $g$ 是恒等。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

**76.3** 对 $R>1$ 取 $h_R(\zeta)=x+R\zeta(y-x)$，从 $\Delta$ 全纯映入 $\mathbb C^n$。两端参数 $0,1/R$ 对应 $x,y$；这条链长度 $\operatorname{arctanh}(1/R)\to0$。因 $k$ 非负，必为零，再由 $0\le c\le k$ 也有 $c=0$。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

**76.4** 设 $d$ 分别表示 $c$ 或 $k$。全纯不增性给 $d_Y(i(x),i(y))\le d_X(x,y)$；再对 $r$ 用一次，$d_X(x,y)=d_X(ri(x),ri(y))\le d_Y(i(x),i(y))$，故等号。双圆盘对角嵌入 $i(z)=(z,z)$ 的全纯左逆可取第一坐标投影，所以对角线上的两点距离对两种定义均为 $\rho_\Delta$。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

**76.5** 对任意连接 $x,y$ 的圆盘链，逐段用条件作估计，再在 $X$ 中用 $d_X$ 的三角不等式，
$$
              d_X(x,y)\le\sum_j d_X(h_j(a_j),h_j(b_j))
                                  \le\sum_j \rho_\Delta(a_j,b_j).
$$
取链下确界即 $d_X\le k_X$。对 $k_X$ 来说，任一给定的 $h$ 和 $a,b$ 本身就是长度为 $\rho_\Delta(a,b)$ 的单段链，故它也满足这个条件。

</div>

[返回第七十六章习题](76_caratheodory_and_kobayashi_distances.md#习题)

## 第七十七章

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

**77.1** 在球中用 $r=1/2$ 的坐标公式，$\Phi_a(b)=(1/2,-\sqrt3/6)$，其范数平方为 $1/4+1/12=1/3$。球距离为 $\operatorname{arctanh}(1/\sqrt3)$。在双圆盘中的两个坐标距离分别为 $\operatorname{arctanh}(1/2)$、$\operatorname{arctanh}(1/3)$，取最大得 $\operatorname{arctanh}(1/2)$。由于 $1/\sqrt3>1/2$，球距离较大，这符合球包含到双圆盘的全纯映射不增加距离。

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

**77.2** $1-\|a\|^2=1-9/25=16/25$。平行单位向量的无穷小量是 $1/(16/25)=25/16$，垂直单位向量为 $1/\sqrt{16/25}=5/4$。对 $v=(1,1)$，平方为
$$
                     \frac{625}{256}+\frac{25}{16}
                        =\frac{1025}{256},
$$
故无穷小量为 $5\sqrt{41}/16$。在相同的 Euclidean 长度下，平行方向的代价比垂直方向大，因为分母分别是 $1-\|a\|^2$ 与其平方根。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

**77.3** 令 $u=\Phi_a(b)$、$r=\|u\|_2>0$、$v=u/r$，取
$$
                        h(\zeta)=\Phi_a^{-1}(\zeta v),\qquad
                        F(z)=\langle\Phi_a(z),v\rangle .
$$
范数和 Cauchy–Schwarz 不等式保证 $h$ 映入球、$F$ 映入圆盘；$h(0)=a,h(r)=b$，且 $F(h(\zeta))=\langle\zeta v,v\rangle=\zeta$。所以这两个映射构成全纯收缩关系，分别对 $c,k$ 使用两向不增性得圆盘上距离均保持。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

**77.4** 假设有双全纯映射，后接多圆盘逐坐标自同构可令它送零到零。由 (77.5) 的双全纯不变性，其在零点的可逆复线性导数将 Euclidean 范数等距送到最大范数。Euclidean 范数平方满足
$\|u+v\|^2+\|u-v\|^2=2\|u\|^2+2\|v\|^2$，所以线性等距的目标必须也满足。取目标的两个标准单位向量 $u=e_1,v=e_2$，最大范数给左侧 $1+1=2$，右侧 $2+2=4$，矛盾。因此这样的双全纯映射不存在。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

**77.5** 球中到零的距离为 $\operatorname{arctanh}\|z\|_2$，多圆盘中为 $\operatorname{arctanh}\|z\|_\infty$。趋于 Euclidean 边界时相应的范数趋于一，故这距离趋无穷。对固定 $x$ 用 $k(x,z)\ge k(0,z)-k(0,x)$ 得同样结论。若 $k(x,z)\le R<\infty$，则 $k(0,z)\le R+k(0,x)$，使相应范数不超过 $\tanh(R+k(0,x))<1$。闭球因此包含在一个 Euclidean 紧子集中；由显式公式 $k(x,z)$ 对 $z$ 连续，闭球在该紧集里是闭集，从而紧。

</div>

[返回第七十七章习题](77_intrinsic_metrics_on_ball_and_polydisc.md#习题)

## 第七十八章

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

**78.1** 对 $\|z\|<1$，任意 $\|w\|\ge1$ 由反三角不等式满足 $\|w-z\|\ge1-\|z\|$；若 $z\ne0$，取 $w=z/\|z\|$ 使等号成立，若 $z=0$ 则取任意单位向量。于是 $\delta(z)=1-\|z\|$，$\psi(z)=\|z\|-1$ 实凸、连续、严格负。对 $-1<c<0$，其子水平集为 $\|z\|<1+c$，闭包含在球内；对 $c\le-1$ 为空集。实凸性使 $\psi$ 的复线限制满足次调和平均不等式，故为负的连续多重次调和穷竭。定理 78.2 于是给单位球的张紧性。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

**78.2** 任一列穿孔圆盘映射 $f_j$ 可取局部一致收敛到闭圆盘值的全纯函数 $f$ 的子列。若 $|f|$ 在某点达到一，则最大模原理使 $f$ 恒为某个单位圆周上的常数，此子列紧致发散。若 $f\equiv0$，也紧致发散，因为穿孔圆盘内任一紧集到零的距离严格正。在剩下的情形，$f$ 不能有零点：否则 $f$ 非恒零可在该零点周围取一个边界无零的小圆，局部一致收敛与 Rouché 定理使充分靠后的 $f_j$ 在此小圆内也有零点，矛盾。因此剩下的极限整个落在穿孔圆盘内。两种结论已覆盖全部情形，故它张紧。多变量穿孔球的 (78.1) 中，极限是向量值，一个坐标在一点变零并不迫使所有坐标共同零点延续。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

**78.3** 将任一圆盘序列写成 $(f_j,g_j)$。先由 $X$ 张紧取 $f_j$ 的良好子列；若它紧致发散，则对任意目标紧集 $L\subset X\times Y$，其第一投影是 $X$ 内紧集，故乘积序列最终在任意参数紧集上避开 $L$。若第一分量局部一致收敛，再对该子列的第二分量用 $Y$ 的张紧性。第二分量发散时同样由第二投影推出乘积发散；否则两分量都局部一致收敛，给到 $X\times Y$ 的全纯极限。

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

**78.4** 对一列 $f_j:\Delta\to X$ 先考察 $\iota\circ f_j:\Delta\to Y$。如果其某子列紧致发散，对于 $X$ 内任一紧集 $L$，$\iota(L)$ 是 $Y$ 的紧集，故同一子列的 $f_j$ 也紧致发散。若某子列局部一致收敛到全纯 $g:\Delta\to Y$，由 $r\iota=\mathrm{Id}$，该子列的 $f_j=r\circ\iota\circ f_j$ 局部一致收敛到 $r\circ g$。复合连续保持紧集上一致收敛（可在极限的紧像附近选有限多个坐标邻域核对）。这个极限全纯且到 $X$，故 $X$ 张紧。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

**78.5** 取非零向量 $u\in\mathbb C^n$，记商映射为 $q:\mathbb C^n\to T$，令 $f_j(\zeta)=q(j\zeta u)$。每个映射在零点均等于 $q(0)$，故不存在紧致发散子列。若有局部一致收敛到 $f:\Delta\to T$ 的子列，取 $q(0)$ 的小邻域上从商映射得到的局部仿射坐标，在一段共同的零参数邻域里可对收敛子列用这张图。Cauchy 估计迫使零参数导数收敛；但该坐标下 $df_j(0)=ju$，其范数无界。矛盾。这给一个紧致但不张紧的复流形。

</div>

[返回第七十八章习题](78_tautness_and_hyperconvex_domains.md#习题)

## 第七十九章

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

**79.1** 有界超凸域由定理 78.2 张紧。第 79.1 节的固定中心论证给 $\kappa(x;v)$ 有限、严格正，并且有一枚圆盘达到它。第 79.3 节归一化试验函数的紧致性给 $\gamma(x;v)$ 的上确界达到，$\gamma\le\kappa$ 保证有限。为了核对严格正，选择 $v_j\ne0$ 的一个坐标，取 $M>\sup_D|z_j|$，令 $F(z)=z_j/M$。该试验函数的导数读数 $|v_j|/(M(1-|x_j/M|^2))$ 严格正，因此上确界也正。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

**79.2** 固定 $x$，在以 $x$ 为中心的小坐标球中，径向圆盘给当 $y\to x$ 时 $0\le k_X(x,y)\le\operatorname{arctanh}(|\varphi(y)|/r)\to0$，这里 $\varphi(x)=0$。对一对趋近序列 $(x_j,y_j)\to(x,y)$，伪距离的三角不等式分别对两边估计，得到
$$
   |k_X(x_j,y_j)-k_X(x,y)|\le k_X(x_j,x)+k_X(y_j,y)\to0 .
$$
这里不要求不同的点已有正距离，所以连续性先于是否为真距离成立。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

**79.3** 设 $a\ne b$，用逐坐标圆盘自同构 $A(z)=(\phi_{a_i}(z_i))_i$，使 $A(a)=0$、$A(b)=w$。令 $r=\max_i|w_i|\in(0,1)$，取 $h(\zeta)=A^{-1}(\zeta w/r)$，是到多圆盘的全纯映射，且 $h(0)=a,h(r)=b$。其参数代价为 $\rho_\Delta(0,r)=\operatorname{arctanh}r$，恰等于 (77.4) 的 $\max_i\rho_\Delta(a_i,b_i)=k_{\Delta^n}(a,b)$。因为一般有 $k\le\ell$，该候选给 $\ell\le k$，故相等并达到。$a=b$ 时两者均为零，也达到。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

**79.4** 对 $\zeta,\xi\in\Delta$，用 $h$ 与 $F$ 的不增性及 $Fh=\mathrm{Id}$，给 $d_X(h(\zeta),h(\xi))\le d_\Delta(\zeta,\xi)=d_\Delta(Fh(\zeta),Fh(\xi))\le d_X(h(\zeta),h(\xi))$，其中 $d$ 可取 $c$ 或 $k$。对无穷小量 $\nu$ 取 $\gamma$ 或 $\kappa$，同理用全纯微分的不增性：
$$
     \nu_X(h(\zeta);dh_\zeta v)\le\nu_\Delta(\zeta;v)
         =\nu_\Delta(Fh(\zeta);dF_{h(\zeta)}dh_\zeta v)
         \le\nu_X(h(\zeta);dh_\zeta v).
$$
因此圆盘同时保持四种读数。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

**79.5** 取 $D=\mathbb B^n\setminus\{0\}$（$n\ge2$）。它仍是有界连通域，所以第七十六章的坐标函数分离点论证给 $0<c_D(x,y)\le k_D(x,y)$ 对 $x\ne y$ 成立，$k_D$ 是距离。但映射 (78.1) 的坐标极限碰到被删掉的零点且在其他参数落入域内，既无到域内的全纯极限子列，也无紧致发散子列，故不张紧。另一方面，第 79.3 节 Carathéodory 两点及无穷小上确界仍达到，因为它们只要求试验函数到有界圆盘及固定一个零点，而不要求目标 $X$ 张紧。

</div>

[返回第七十九章习题](79_extremal_discs_and_intrinsic_metric_topology.md#习题)

## 第八十章

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

**80.1** 取 $T_1(w)=(w-1)/(w+1)$，于是 $k_H(1,s)=\operatorname{arctanh}(|s-1|/(s+1))=\tfrac12|\log s|$。最后一步按 $s\ge1$ 与 $s<1$ 分别代入 $\operatorname{arctanh}r=\tfrac12\log((1+r)/(1-r))$ 即得。$s\downarrow0$ 时它趋无穷。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

**80.2** 令 $F(z)=1-z_1$，因 $|z_1|<1$，故实部严格正，并且 $F(p)=0$。$F(x)=1,F(z)=t$，所以 $k_{\Delta^2}(x,z)\ge k_H(1,t)=\tfrac12\log(1/t)$。第七十七章的精确公式取两个分量中的最大值；当 $t\le1/2$ 时是 $\operatorname{arctanh}(1-t)=\tfrac12\log((2-t)/t)$，当 $t>1/2$ 时是 $\operatorname{arctanh}(1/2)=\tfrac12\log3$。两种取值都与所给下界一致，且 $t\downarrow0$ 时下界和精确公式同为对数发散。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

**80.3** 令 $r=|T_u(w)|$。由 $\operatorname{arctanh}r=\tfrac12\log((1+r)^2/(1-r^2))\ge\tfrac12\log(1/(1-r^2))$ 和 (80.3)，得
$$
       k_H(u,w)\ge \tfrac12\log\frac{|w+\bar u|^2}
                                              {4\operatorname{Re}u\,\operatorname{Re}w}.
$$
取 $|w|<|u|/2$，则 $|w+\bar u|\ge|u|-|w|>|u|/2$，故右侧至少为 $\tfrac12\log(1/\operatorname{Re}w)+\tfrac12\log(|u|^2/(16\operatorname{Re}u))$。将常数部分的负值或零吸收进 $C$ 即得。这只依赖于实部及一个小邻域，没有要求虚部趋零的速度与实部相同。

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

**80.4** 一个全纯试验函数 $f:D\to\Delta$ 在复维 $\ge2$ 的孤立缺点处由 Hartogs 延拓成为全纯 $F:\mathbb B^n\to\mathbb C$。因 $|f|<1$，连续性使 $|F(0)|\le1$；若在零点达到模一，最大模原理使 $F$ 为模一常数，与补集上的 $|f|<1$ 矛盾。故 $F$ 仍映到圆盘。反方向，任何完整球的试验函数都可限制到 $D$，而两点读数不变。所以 (76.3) 的两种上确界完全相等。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

**80.5** 由 (80.7) 可用完整球的距离。在给定直线上，(77.3) 的 $\Phi_a(b)$ 范数就是 $|(s-t)/(1-st)|$，于是
$$
         k_D(a,b)=\operatorname{arctanh}\frac{|s-t|}{1-st}
                   =|\operatorname{arctanh}s-\operatorname{arctanh}t|.
$$
若取 $s_j=1/(j+2)$，$\operatorname{arctanh}s_j\to0$，故这些点两两距离趋零，构成 Cauchy 列；Euclidean 极限为零点，不在 $D$ 中。而 (80.5) 的有界域下界确保不能有别的 $k_D$ 极限。

</div>

[返回第八十章习题](80_kobayashi_completeness_and_punctured_balls.md#习题)

## 第八十一章

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

**81.1** 按 (81.3)，法向单位向量的无穷小量 $\kappa_N=R/(2R\delta-\delta^2)$，复切单位向量的量 $\kappa_T=1/\sqrt{2R\delta-\delta^2}$。前者满足 $\delta\kappa_N=R/(2R-\delta)\to1/2$，后者满足 $\sqrt\delta\kappa_T=1/\sqrt{2R-\delta}\to1/\sqrt{2R}$。两极限都正且有限，但放缩幂不同。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

**81.2** 映射 $(z_1,z_2)\mapsto(z_1/a,z_2/b)$ 将椭球双全纯送到单位球。新点为 $(1-\delta/a,0)$，两坐标单位向量送为 $(1/a,0)$ 和 $(0,1/b)$。故法向量代价
$$
    \frac{1/a}{1-(1-\delta/a)^2}=\frac{a}{2a\delta-\delta^2},
$$
复切向量代价
$$
    \frac{1/b}{\sqrt{1-(1-\delta/a)^2}}
                    =\frac{a}{b\sqrt{2a\delta-\delta^2}}.
$$
当 $\delta\downarrow0$，它们分别与 $\delta^{-1}$、$\delta^{-1/2}$ 同阶，而第二个量的常数依赖 $b$。这里用双全纯映射得到等号，而非切球夹逼。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

**81.3** 以 $p+R\nu_p$ 为中心的球满足 $(s-R)^2+|y|^2<R^2$，所以其点满足 $s>R-\sqrt{R^2-|y|^2}\ge |y|^2/(2R)$。选择 $R$ 小到 $1/(2R)\ge C$ 且球全在 (81.1) 的坐标圆柱中，就有 $s>g_p(y)$。因此球在 $D$ 内。对 $0<\delta<R$，$z=p+\delta\nu_p$ 到球补集的距离为 $R-(R-\delta)=\delta$。由于 $D$ 包含该球，$z$ 到 $D$ 的补集至少距离 $\delta$；又因为 $p\in\partial D$、$|z-p|=\delta$，所以正好为 $\delta$。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

**81.4** 在线性支撑函数 $F(w)=\langle w-p,\nu_p\rangle$ 下，$dF_z(v)=\langle v,\nu_p\rangle$，且 $F(z)=\delta>0$。后接 $T_\delta(w)=(w-\delta)/(w+\delta)$，它在 $w=\delta$ 处导数为 $1/(2\delta)$ 并将此点送到圆盘中心，所以试验函数 $T_\delta\circ F$ 在 $z$ 的 Carathéodory 读数为 $|\langle v,\nu_p\rangle|/(2\delta)$。由上确界得到 (81.5)。若 $v$ 是复切向量，则 $\langle v,\nu_p\rangle=0$，这个测试函数便完全看不到它。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

**81.5** 对 $v_\delta$，复法向和复切向平方范数分别是 $\delta^2\|A\|^2$ 与 $\delta\|B\|^2$。代入 (81.4)，得到
$$
    0<\frac{\|A\|^2}{4}+\frac{\|B\|^2}{2R_{\rm out}}
       \le\gamma_D(z;v_\delta)^2\le\kappa_D(z;v_\delta)^2
       \le\|A\|^2+\frac{\|B\|^2}{R_{\rm in}}<\infty .
$$
取平方根就是所需统一上下界。对法向用 $\delta$ 缩放、对复切方向用 $\sqrt\delta$ 缩放，恰好抵消两种不同的发散速度；若对两个方向都只用 $\delta$，复切部分的代价会随 $\delta\downarrow0$ 衰减为零。

</div>

[返回第八十一章习题](81_anisotropic_boundary_bounds_from_tangent_balls.md#习题)

## 第八十二章

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

**82.1** 在单位圆盘中 $\log|z|$ 次调和、非正，在零点有规定的对数奇点，因而是候选。任一其他候选由 (82.2) 都不超过它，于是 $g_\Delta(z,0)=\log|z|$。将 $\phi_a(z)=(z-a)/(1-\bar a z)$ 用作双全纯变换，由 (82.1) 的不变性得 $g_\Delta(z,a)=g_\Delta(\phi_a(z),0)=\log|\phi_a(z)|$。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

**82.2** 令 $L(z)=(z-c)/R$，它将所给球双全纯送到单位球。球心对应零点，因此 $g_{B(c,R)}(z,c)=\log(\|z-c\|/R)$。若极点为 $a$，新极点是 $L(a)$；由 (82.5) 得 $g_{B(c,R)}(z,a)=\log\|\Phi_{L(a)}(L(z))\|_2$。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

**82.3** 极值族限制使大域的 Green 函数不超过小域的 Green 函数，故
$$
 \log\frac{\|z-a\|}{R}=g_{B(a,R)}(z,a)
              \le g_D(z,a)\le g_{B(a,r)}(z,a)
                            =\log\frac{\|z-a\|}{r}.
$$
这里 $z$ 落在内球中，使得三个值均定义。上下界分别为 $\log\|z-a\|$ 减去两个固定半径的对数，所以对数奇点的系数恰为一。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

**82.4** 第一坐标 $\phi_{1/3}(0)=-1/3$，第二坐标 $\phi_0(1/2)=1/2$；由 (82.5)，$g_{\Delta^2}(z,a)=\log\max(1/3,1/2)=\log(1/2)$。试验函数取 $F(w_1,w_2)=w_2$，有 $F(a)=0$，且 $\log|F(z)|=\log(1/2)$，直接达到 (82.4) 的下界。

</div>

<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

**82.5** 固定 $z\ne a$，对 $R>\|z-a\|$ 取 $h_R(\zeta)=a+R\zeta(z-a)/\|z-a\|$。该圆盘全纯映入 $\mathbb C^n$，满足 $h_R(0)=a,h_R(\|z-a\|/R)=z$。任一候选 $u$ 的拉回由 (82.2) 有 $u(z)\le\log(\|z-a\|/R)$，令 $R\to\infty$ 得 $u(z)=-\infty$。在 $a$ 也由定义为 $-\infty$，所以只有恒 $-\infty$ 的候选，Green 函数恒为 $-\infty$。

</div>

[返回第八十二章习题](82_pluricomplex_green_function_and_intrinsic_bounds.md#习题)

## 第八十三章

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

**83.1** 对 $0<\|z-a\|<r$，取 $h(\zeta)=a+r\zeta(z-a)/\|z-a\|$。像完全落在 $B(a,r)\subset D$，参数 $t=\|z-a\|/r$ 对应 $z$。候选 $u$ 的 $u\circ h$ 满足 (82.2) 的条件，所以 $u(z)\le\log t$。对候选取上确界得到 $g_D(z,a)\le\log(\|z-a\|/r)$。

</div>

<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

**83.2** 取有限 $R>\sup_D\|z-a\|$，候选 $u(z)=\log(\|z-a\|/R)$ 在 $z\ne a$ 有限，故 $g_D(z,a)\ge u(z)>-\infty$，又由候选均非正得 $g_D\le0$。命题 83.1 证明这个上确界自身 psh，故若某内点取零，可用局部圆盘最大值原理推出整个连通域上恒零，矛盾于对数极点。所以 $g_D(z,a)<0$。这里上确界保留有限性与上界，并不自动保留上半连续性；例如在实直线上，一列有界连续函数可以单调升到一个在点处低于邻近极限的函数（如 $f_j(x)=\min(1,j|x|)$）。命题中的正则化及次平均论证正是排除这种跳变的具体步骤。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

**83.3** 取 $C>\log(R/r)/\varepsilon$，则在 $|z-a|=r$ 上 $C\psi(z)\le-C\varepsilon<-\log(R/r)=h(z)$。因为严格不等式在球面附近仍成立，可在球内取 $h$、球外取 $\max(h,C\psi)$，于球面附近都是同一函数。有限最大值的次平均性质与两区的局部重合使所得 $v$ 为 psh；它非正且具有原来的对数极点。所以 $v$ 是候选，球外有 $g_D\ge v\ge C\psi$，即 (83.3)。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

**83.4** 第八十章证明 $c_D=c_{\mathbb B^n}$ 于穿孔域的点对上（习题 80.4），而该章的横向扰动事实上给一个单圆盘，其参数代价趋近 $k_{\mathbb B^n}(a,z)$。所以 $\ell_D\le k_{\mathbb B^n}(a,z)$；反方向由包含映射得 $\ell_D\ge k_D\ge k_{\mathbb B^n}$。于是 (82.4) 的上下界都成为 $\log\tanh k_{\mathbb B^n}(a,z)=g_{\mathbb B^n}(z,a)$，故等于它。让 $z\to0$，因为 $a\ne0$，(82.5) 给极限 $\log\|\Phi_a(0)\|=\log\|a\|<0$，而零点是穿孔域的边界点。这违反 (83.4) 的超凸域必要边界行为，故它不是超凸域。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

**83.5** 公式 $g_{\mathbb B^n}(z,0)=\log\|z\|$ 给 $\{g<-s\}=\{\|z\|<e^{-s}\}$，包含极点。实 $2n$ 维 Lebesgue 体积在标量伸缩 $z\mapsto e^{-s}z$ 下乘 $(e^{-s})^{2n}=e^{-2ns}$，故这就是相对体积比。因 $e^{-s}<1$，其闭包包含在单位球内的紧子集，故相对紧。

</div>

[返回第八十三章习题](83_green_envelopes_and_hyperconvex_boundary_values.md#习题)

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

**84.1** 由全纯性，$\partial^2|F|^2/(\partial z_j\partial\bar z_k)=F_{z_j}\overline{F_{z_k}}$。记列向量 $b=(F_{z_j})$，则 $H_u=bb^*$，任意向量 $x$ 满足 $x^*H_ux=|b^*x|^2\ge0$。其秩为 $1$ 或 $0$，所以 $u$ 多重次调和；当 $n\ge2$ 时行列式为零，由 (84.2) 有 $\mathrm{MA}(u)=0$。

</div>

<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

**84.2** $H_u=\operatorname{diag}(\lambda_1,\ldots,\lambda_n)$，故 $\mathrm{MA}(u)=(n!/\pi^n)\prod_j\lambda_j\,dV$。各因子圆盘的面积为 $\pi R_j^2$，Fubini 定理给多圆盘体积 $\pi^n\prod_j R_j^2$，于是质量为 $n!\prod_{j=1}^n(\lambda_jR_j^2)$。若任意 $\lambda_j=0$，质量为零，符合退化方向的判据。

</div>

<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

**84.3** 取 $u(z)=\lambda^{1/n}(\|z\|^2-R^2)$，复 Hessian 为 $\lambda^{1/n}I$，半正定且行列式 $\lambda$，因此 (84.2) 给所需密度。边界 $u=0$。若另有 $v$ 满足条件，则相同边界值和相同密度允许以 $(u,v)$ 和 $(v,u)$ 分别使用命题 84.1，得到 $u\le v$ 与 $v\le u$。$\lambda=0$ 时仍适用，唯一解为零函数。

</div>

<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

**84.4** $u-v=(\|z\|^2-1)/2$，比较集为单位球，球面上其梯度非零。两次 Hessian 分别为 $I$ 和 $I/2$，故密度分别为 $n!/\pi^n$ 和 $2^{-n}n!/\pi^n$。单位球体积为 $\pi^n/n!$，由此得到积分 $\int_{\{u<v\}}\mathrm{MA}(u)=1$，$\int_{\{u<v\}}\mathrm{MA}(v)=2^{-n}$。不等式是后者不大于前者。

</div>

<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

**84.5** 酉对角化后，$m$ 个零特征值变成 $\eta$，其他变成 $\mu_j+\eta$。故
$$
 \det(A+\eta I)=\eta^m\prod_{j=1}^{n-m}(\mu_j+\eta)
        =\left(\prod_{j=1}^{n-m}\mu_j\right)\eta^m
                                +O(\eta^{m+1}).
$$
系数严格正，故次数恰为 $m$。若 $m=n$，乘积为空而取 $1$，此式精确等于 $\eta^n$，不是零。

</div>

[返回第八十四章习题](84_smooth_complex_monge_ampere_and_comparison.md#习题)

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

**85.1** $f'=(1+t)^{-1}$、$f''=-(1+t)^{-2}$，故 $f'+tf''=(1+t)^{-2}$。由 (85.1) 有 $\mathrm{MA}(u)=(n!/\pi^n)(1+t)^{-n-1}\,dV$，而 (85.2) 给球内质量 $(R^2/(1+R^2))^n$。令 $R\to\infty$，球递增穷尽全空间，故总质量为 $1$。

</div>

<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

**85.2** 将 $R^2=s^2\epsilon$ 代入 (85.4)，消去正因子 $\epsilon$ 得 $\mu_\epsilon(B(0,s\sqrt\epsilon))=(s^2/(s^2+1))^n$。特别地，$s=1$ 时质量为 $2^{-n}$。这说明半径与 $\sqrt\epsilon$ 同阶时仍能捕获不依赖 $\epsilon$ 的一部分质量。

</div>

<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

**85.3** 单位球面 $t=1$ 时对数的参数是 $1$，边界值为零。加常数不改变复 Hessian，乘以 $1/2$ 保持半正定，所以 $v_\epsilon$ 光滑且严格多重次调和。当 $t>0$ 时逐点极限为 $\frac12\log t=\log\|z\|$，而 $t=0$ 时极限为 $-\infty$。有 $\mathrm{MA}(v_\epsilon)=2^{-n}\mu_\epsilon$。球内的紧支撑连续函数可在球外补零得到全空间的紧支撑连续函数，故由 85.3 节的弱收敛证明，得到弱极限 $2^{-n}\delta_0$。

</div>

<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

**85.4** 对 $t>0$，切向特征值 $mt^{m-1}$，径向特征值 $mt^{m-1}+m(m-1)t^{m-1}=m^2t^{m-1}$；二者都正（$n=1$ 时无切向因子）。在原点，$m=1$ 时矩阵为 $I$ 而秩为 $n$，$m>1$ 时矩阵为零而秩为零。代入 (85.1) 得密度
$$
       \frac{n!}{\pi^n} m^{n+1}t^{n(m-1)}\,dV,
$$
其中 $m=1$ 时 $t^0=1$。代入 (85.2)，质量为 $(R^2m(R^2)^{m-1})^n=m^n R^{2mn}$。

</div>

<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

**85.5** 由 (85.2)，$(R^2 f'(R^2))^n=aR^{2n}$。多重次调和性给 $(tf'(t))'\ge0$，且 $tf'(t)\to0$ 当 $t\downarrow0$，故 $tf'(t)\ge0$。取唯一非负的 $n$ 次根，再除以 $R^2>0$，得到 $f'(R^2)=a^{1/n}$，对所有 $0<R<R_0$ 成立。积分并用 $f$ 在零点的连续性，得到 $f(t)=a^{1/n}t+f(0)$ 对 $0\le t<R_0^2$ 成立。反过来此势的 Hessian 为 $a^{1/n}I$，球内质量确为 $aR^{2n}$。

</div>

[返回第八十五章习题](85_radial_monge_ampere_and_dirac_mass.md#习题)

## 第八十六章

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

**86.1** 用第八十四章的 $d^c=i(\bar\partial-\partial)$，由 $dS=0$ 有 $\mathcal D v\wedge S=(4\pi)^{-1}d(d^c v\wedge S)$。因为 $v$ 紧支撑，$d^c v\wedge S$ 也紧支撑于 $D$；在无边界的开流形 $D$ 上对紧支撑形式用 Stokes 积分为零。这不涉及 $\partial D$ 的几何，故无须其光滑。

</div>

<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

**86.2** 记 $\omega_j=dx_j\wedge dy_j/\pi$；$\omega_j^2=0$ 且 $\omega_1\wedge\omega_2=\omega_2\wedge\omega_1$。于是 $\mathcal D u=a\omega_1+b\omega_2$、$\mathcal D v=c\omega_1+d\omega_2$，相乘得到 $(ad+bc)\omega_1\wedge\omega_2$，即 $(ad+bc)dV/\pi^2$。单位实四维球体积为 $\pi^2/2$，质量为 $(ad+bc)/2$。另由 (84.2)，$\mathrm{MA}(u+v)=2(a+c)(b+d)dV/\pi^2$，减去 $\mathrm{MA}(u)+\mathrm{MA}(v)=2(ab+cd)dV/\pi^2$ 后除以 $2$，所得恰是上述混合密度。

</div>

<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

**86.3** 在单位尺度上令 $s_r(w)=rw$，$\tilde u_j=u_j\circ s_r$，仍光滑 psh，$\sup_{\overline B(0,2)}|\tilde u_j|=\sup_{\overline B(0,2r)}|u_j|$。因 $s_r$ 全纯，$s_r^*\mathcal D u_j=\mathcal D\tilde u_j$；同时 $s_r^*\beta=r^2\beta$。对原顶次形式作变量代换，球内积分变成
$$
 r^{2(n-p)}\int_{B(0,1)}
      \mathcal D\tilde u_1\wedge\cdots\wedge
                      \mathcal D\tilde u_p\wedge\beta^{n-p}.
$$
对半径 $1$ 和 $2$ 的闭球应用 (86.5)（前者覆盖开球，测度非负）。常数只取决于固定球及 $n,p$，代回即得所需结论。

</div>

<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

**86.4** 由 84.1 的解，$H_u=bb^*$，$b=(F_{z_j})$，其秩至多 $1$。在一点酉变换后 $\mathcal D u=\lambda\omega_1$，其中 $\lambda=\|b\|^2\ge0$，$\omega_j=dx_j\wedge dy_j/\pi$ 为新坐标下的标准因子。因 $\omega_1\wedge\omega_1=0$，第一种混合形式消失。又 $\beta=\sum_j\omega_j$，故 $\mathcal D u\wedge\beta^{n-1}=(n-1)!\lambda\,dV/\pi^n$。当 $dF\ne0$ 时 $\lambda>0$，所以第二种形式的密度严格正。

</div>

<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

**86.5** 对给定 $K\Subset D$，选紧集 $L$ 包含 $K$ 的邻域且 $L\Subset D$。局部一致有界性给有限常数 $B_j=\sup_{k\ge1}\sup_L |u_{j,k}|$。应用 (86.5) 得每组独立的 $k_1,\ldots,k_p$ 所对应的混合质量均不超过 $C\prod_j B_j$。此上界与所有下标无关，故成立。

</div>

[返回第八十六章习题](86_local_mixed_monge_ampere_mass_estimates.md#习题)

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

**87.1** 将 $\mathcal D v_1\wedge\mathcal D u_2$ 加上又减去，可得
$$
 \begin{aligned}
 M(u_1,u_2)-M(v_1,v_2)
  &=\mathcal D(u_1-v_1)\wedge\mathcal D u_2\\
  &\quad+\mathcal D v_1\wedge\mathcal D(u_2-v_2).
 \end{aligned}
$$
对紧支撑测试函数 $\varphi$ 积分，由 (86.3) 移导数，得到 $\int(u_1-v_1)\mathcal D\varphi\wedge\mathcal D u_2+\int(u_2-v_2)\mathcal D\varphi\wedge\mathcal D v_1$。取 $K=\operatorname{supp}\varphi\subset\operatorname{int}L\Subset D$，在 $K$ 上用 $-C\beta\le\mathcal D\varphi\le C\beta$ 控制混合密度，随后用 (86.5) 的 $p=1$ 情形，结果至多
$$
 C_{\varphi,L}\big(\|u_1-v_1\|_{C(L)}\|u_2\|_{C(L)}
                     +\|u_2-v_2\|_{C(L)}\|v_1\|_{C(L)}\big).
$$
这就是 $n=2$ 的 (87.2)，因各个势的范数都可被 $B$ 控制。

</div>

<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

**87.2** Pluriharmonic 意味着 $\mathcal D h=0$，且 $h$ 沿任意解析圆盘调和，故 $u+h$ 仍 psh。取光滑 psh 逼近 $u^\epsilon$，则 $u^\epsilon+h$ 也是光滑 psh，且局部一致收敛到 $u+h$。光滑情形因 $\mathcal D(u^\epsilon+h)=\mathcal D u^\epsilon$，两者的 Monge–Ampère 测度完全相同。应用定理 87.1 取极限即得 $\mathrm{MA}(u+h)=\mathrm{MA}(u)$，无需 $h\ge0$。

</div>

<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

**87.3** 记 $t=|z_1|^2$，$f_\epsilon(t)=(t+\epsilon)^{1/2}$，则 $f_\epsilon'+t f_\epsilon''=(t+2\epsilon)/(4(t+\epsilon)^{3/2})>0$。由于 $u_\epsilon$ 只依赖于 $z_1$，复 Hessian 唯一可能非零的元素为这个正数，故半正定。其与 $u$ 的差非负且不超过 $\sqrt\epsilon$（平方后使用 $(\sqrt{t}+\sqrt\epsilon)^2\ge t+\epsilon$），所以一致收敛。极限 $u$ 连续 psh，因为圆盘次平均不等式在一致极限下保持。$n\ge2$ 时 $H_{u_\epsilon}$ 的秩为 $1<n$，行列式恒为零，故光滑 $\mathrm{MA}(u_\epsilon)=0$。按定理 87.1 所定义的极限测度也恒为零。

</div>

<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

**87.4** 取 $u,v$ 的光滑 psh 逼近序列，二者之和也光滑 psh，且局部一致逼近 $u+v$。对每个光滑近似，线性算子 $\mathcal D$ 将和变为两个形式之和，而两种形式次数均为偶数，故可以用二项式公式展开其 $n$ 次外积。按定理 87.1 每一项都弱收敛到题述的混合测度，有限和可以逐项取极限，得到等式。所有混合测度非负，且 $j=0,n$ 的两项分别为 $\mathrm{MA}(v)$、$\mathrm{MA}(u)$，因而得测度序；当 $n=1$ 实际为等号。

</div>

<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

**87.5** $u_k$ 光滑，径向 $f_k(t)=t^k/k$ 给 $f_k'+tf_k''=k t^{k-1}\ge0$，故在 $n=1$ 时 psh。对 $|z|\le1$，$0\le u_k\le1/k$，所以一致趋于零。依 (85.2) 取 $n=1,R=1$，原函数在全空间光滑，因此 $\int_{\Delta}\mathrm{MA}(u_k)=f_k'(1)=1$。但任意 $0<r<1$ 的小球的质量是 $r^{2k}\to0$，每个紧支撑测试函数都被这样的球包含，积分趋于零，即弱极限是零测度。测试函数 $1$ 不紧支撑于 $\Delta$，质量朝边界逃逸，故全域积分不随之收敛到零。

</div>

[返回第八十七章习题](87_continuous_psh_monge_ampere_by_uniform_approximation.md#习题)

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

**88.1** 在 $\Delta$ 内 $u<0=v$，在边界二者相等，故比较集为整个 $\Delta$。由 (84.2) 在 $n=1$ 的归一化，$\mathrm{MA}(u)=dV/\pi$，$\mathrm{MA}(v)=0$。单位圆盘面积为 $\pi$，因此两者总质量分别为 $1$ 与 $0$，满足 $\int_{\{u<v\}}\mathrm{MA}(v)\le\int_{\{u<v\}}\mathrm{MA}(u)$。

</div>

<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

**88.2** 设 $F_s=\{v-u\ge s\}$，连续性使它在 $D$ 中相对闭。因 $D$ 有界，若 $F_s$ 不相对紧于 $D$，存在 $F_s$ 中一列点趋于某个 $p\in\partial D$。在这列点上，$v-u\ge s>0$，故在 $p$ 的边界上极限至少为 $s$，与 (88.1) 矛盾。由此 $F_s$ 的闭包包含于 $D$，且有界闭，故为紧集。

</div>

<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

**88.3** 87.3 的解已用明确的局部一致光滑 psh 逼近证明 $u=|z_1|$ 连续 psh，并得到 $n\ge2$ 时 $\mathrm{MA}(u)=0$。因此由命题 88.2，$u$ 为最大 psh。这个性质是对所有 psh 比较函数而言的，不是实变量的严格凸性，也不是在点上取局部实变量极大值。此例沿 $z_2,\ldots,z_n$ 方向完全平坦，在某些方向有曲率并不足以使复 Hessian 的全行列式非零，因此不冲突。

</div>

<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

**88.4** $H_u=\operatorname{diag}(a_1,\ldots,a_n)$，行列式为 $\prod_j a_j$。若有某个 $a_j=0$，则 $\mathrm{MA}(u)=0$，由命题 88.2 得最大性。若所有 $a_j>0$，取 $0<\eta<\min_j a_j$，在单位球中令 $v=u+\eta(1-\|z\|^2)$；它的 Hessian 为 $\operatorname{diag}(a_j-\eta)$，正定，故是 psh。在球面 $v=u$，球内 $v>u$，因此 $u$ 非最大 psh。于是当且仅当至少有一个零系数时为最大。

</div>

<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

**88.5** 边界差值为零给出 (88.1) 的双向条件。为得 $v\le u$，令 $v_\eta=v+\eta(\|z\|^2-M)$，其中 $M>\sup_D\|z\|^2$；由混合展开有 $\mathrm{MA}(v_\eta)\ge\eta^n\beta^n$。若 $\{u<v_\eta\}$ 非空，比较原理使该集的严格正 $\eta^n\beta^n$ 质量不超过 $\mathrm{MA}(u)$ 的零质量，矛盾。于是令 $\eta\downarrow0$ 得 $v\le u$。交换 $u,v$ 同理得到 $u\le v$，故相等。若只有 $v-u$ 边界上极限非正，则第一方向仍成立而只能得到 $v\le u$；例如 $u=0,v=-1$ 满足条件但不相等。

</div>

[返回第八十八章习题](88_continuous_comparison_and_maximality.md#习题)

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

**89.1** 任选 $\rho>0$ 使 $B(a,\rho)\subset D$。由域和集合单调性，对 $0<r<\rho$，
$$
 C_D(\{a\})\le C_{B(a,\rho)}(\{a\})
        \le C_{B(a,\rho)}(\overline B(a,r))
        = (2\log(\rho/r))^{-n}.
$$
最后等式来自同心球公式 (89.5) 的平移版本：平移光滑势不改 Hessian，将其近似测度一起平移取极限亦成立。令 $r\downarrow0$ 得容量为零。可数集由单点组成，(89.1) 的可数次可加性上界给总容量不超过所有单点容量之和，即为零。

</div>

<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

**89.2** 令 $C=(2\log(R/r))^{-n}$。固定 $R$ 增加 $r$，则 $R/r$ 与正对数均下降，故 $C$ 严格增加，这与集合包含单调一致。固定 $r$ 增加 $R$，则对数上升，$C$ 严格下降，与在更大的域上取测试势更受限制的域单调性一致。形式求导也给 $\partial C/\partial r=n2^{-n}r^{-1}[\log(R/r)]^{-n-1}>0$、$\partial C/\partial R=-n2^{-n}R^{-1}[\log(R/r)]^{-n-1}<0$。

</div>

<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

**89.3** 在开内球 $B(0,r)$，$h$ 常值，故测度为零；在外环域 $r<\|z\|<R$，其径向 Hessian 特征值为零，与第八十五章的对数势计算相同，故测度也为零。命题 88.2 证明这两个域上的最大性。但是对任意 $r<r_1<R$，$h$ 在球面 $\|z\|=r_1$ 上等于固定值 $h_1=c\log(r_1^2/R^2)>-1$。取 $G=B(0,r_1)\Subset D$ 和比较函数 $v\equiv h_1$，这是 psh 且边界等于 $h$，在内球中却有 $v>h=-1$，所以全域最大性失败。该反例与 (89.4) 的球面非零质量相符，且没有依赖未证明的连续最大性的反向命题。

</div>

<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

**89.4** 令 $x=\log(R/r)>0$，则 $r=Re^{-x}$，且 $r\downarrow0$ 当且仅当 $x\to+\infty$。容量与 $r^{2n}$ 的比值成为
$$
 \frac{e^{2nx}}{2^n R^{2n}x^n}.
$$
利用指数级数下界 $e^{2nx}\ge (2nx)^{n+1}/(n+1)!$，该比值至少是一个只依赖 $n,R$ 的正常数乘 $x$，故趋于无穷。

</div>

<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

**89.5** 仿射全纯双射 $s$ 将 $s(D)$ 上的允许测试势 $v$ 与 $D$ 上的 $v\circ s$ 一一对应，因为 psh 的圆盘测试在双全纯复合下保持，值域和连续性也保持。光滑时有 $\mathcal D(v\circ s)=s^*(\mathcal D v)$，故 $\mathrm{MA}(v\circ s)=s^*(\mathrm{MA}(v))$。对任意紧支撑连续测试函数换元，得到 $\int_D\varphi\,\mathrm{MA}(v\circ s)=\int_{s(D)}(\varphi\circ s^{-1})\,\mathrm{MA}(v)$。一般连续情形对 $v$ 使用定理 87.1 的光滑逼近，复合后仍局部一致光滑逼近，故测试积分恒等式依然成立。Radon 测度由测试积分唯一决定，因此 $\mathrm{MA}(v\circ s)(E)=\mathrm{MA}(v)(s(E))$。对一一对应的测试势取上确界即得容量相等；这里换元所含的 Jacobian 已经纳入顶次形式的拉回，不应再额外乘一个体积伸缩因子。

</div>

[返回第八十九章习题](89_relative_monge_ampere_capacity_of_balls.md#习题)

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

**90.1** 圆盘的归一单项式为 $e_j(z)=\sqrt{(j+1)/\pi}\,z^j$，$j\ge0$。在原点取值只有 $e_0$ 贡献，故 $I_0(0)=1/\pi$。取值为零的函数展开系数中 $a_0=0$；对方向 $v\in\mathbb C$，只有 $e_1$ 的方向导数贡献，为 $\sqrt{2/\pi}\,v$，故在 $\sum_{j\ge1}|a_j|^2\le1$ 下的最大平方导数是 $I_1(0;v)=2|v|^2/\pi$。除以 $I_0$，得到 $g_{\Delta,0}(v)=2|v|^2$，与多圆盘度量的 $n=1$ 情形一致。

</div>

<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

**90.2** 若 $h$ 是 $D_2$ 上范数不超过 $1$ 的平方可积全纯函数，则限制到 $D_1$ 后积分只在较小域求，范数也不超过 $1$，取值与方向导数不变。同时若 $h(z)=0$，限制后仍满足该条件。分别比较 (90.1) 的允许函数族，得两个极值单调性。但 (90.2) 的度量是二者之商：两个非负数同时增加，并不能决定商的变化方向（例如分子和分母原为 $1,1$，改为 $2,1$ 得商 $2$，改为 $1,2$ 得商 $1/2$）。因此这两个不等式本身不构成度量单调性的证明。

</div>

<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

**90.3** 若 $v\ne0$，线性函数 $f(w)=\sum_j\bar v_jw_j/\|v\|$ 将球送入圆盘，在原点为零且方向导数为 $\|v\|$，故 Carathéodory 范数至少为 $\|v\|$。反之对任意 $F:\mathbb B^n\to\Delta$，先与 $\phi_{F(0)}$ 复合为 $f$，再在圆盘 $\zeta\mapsto \zeta v/\|v\|$ 上使用 Schwarz 引理，得 $|\partial_vF(0)|/(1-|F(0)|^2)\le\|v\|$。故精确范数为 $\|v\|$。由 (13.3)，Bergman 范数为 $\sqrt{n+1}\|v\|$，比值为 $\sqrt{n+1}$；若 $v=0$，两者皆零，不取比值。

</div>

<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

**90.4** 穿孔球的度量与球的限制相同。任意两点 $z_k,z_l$ 的直线段沿正实半径，均留在穿孔球内且半径不超过 $1/2$。由 (13.3)，沿径向的长度密度为 $\sqrt{n+1}/(1-r^2)\le (4/3)\sqrt{n+1}$。故
$$
  b_D(z_k,z_l)\le (4/3)\sqrt{n+1}
                    |(k+1)^{-1}-(l+1)^{-1}|\longrightarrow0
$$
当 $k,l\to\infty$。另一方面 $b_D$ 收敛必导致 Euclidean 收敛（90.2 节），而此列唯一 Euclidean 极限为被删去的 $0$，不属于 $D$，故其在 $D$ 内无 Bergman 极限。

</div>

<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

**90.5** 固定中心 $x$ 和有限半径 $R\ge0$。因 $D$ 有界，闭球中任意序列有 Euclidean 收敛子列，极限 $p\in\overline D$。若 $p\in\partial D$，定理 90.1 使子列到 $x$ 的距离趋于无穷，与距离不超过 $R$ 矛盾。因此 $p\in D$；90.2 节的局部比较使 Euclidean 收敛推出 Bergman 距离收敛，再用三角不等式得 $b_D(x,p)\le R$。故每个序列均有极限仍在该闭球的 Euclidean 收敛子列，闭球为 Euclidean 紧集。

</div>

[返回第九十章习题](90_bergman_derivative_extremals_and_completeness.md#习题)

## 第九十一章

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

**91.1** 记 $t=|z|^2$，则 $\log g=\log2-2\log(1-t)$，直接求混合导为 $\partial_z\partial_{\bar z}\log g=2/(1-t)^2=g$。在一维，(91.1) 为 $R=-\partial_z\partial_{\bar z}g+(\partial_zg)(\partial_{\bar z}g)/g=-g\,\partial_z\partial_{\bar z}\log g=-g^2$。于是 (91.2) 对任意 $v\ne0$ 给 $H=R|v|^4/(g^2|v|^4)=-1$；(91.3) 给 $\operatorname{Ric}_{z\bar z}=R/g=-g$。

</div>

<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

**91.2** 固定坐标 $i$，(91.4) 给 $R_{i\bar i i\bar i}=-2(n+1)$，而 $g_{i\bar i}=n+1$，故该方向 $H=-2/(n+1)$。若 $i\ne k$，则 $R_{i\bar i k\bar k}=-(n+1)$；两个方向的长度平方均为 $n+1$，归一化双截面曲率为 $-1/(n+1)$。缩放任意方向的向量不改变这些归一化值。

</div>

<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

**91.3** 若恰有 $m$ 个非零坐标的模长为 $s>0$，则 (91.6) 的分子绝对值为 $ms^4$，分母为 $(ms^2)^2$，因此 $H_0(v)=-1/m$。特别地 $m=1$ 时为 $-1$，$m=n$ 时为 $-1/n$，恰与区间端点一致。

</div>

<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

**91.4** 令 $\tilde g=ag$。逆矩阵变为原来的 $a^{-1}$ 倍。在 (91.1) 中第一项乘 $a$，第二项因两个度量导数各乘 $a$、逆矩阵乘 $a^{-1}$，总共也乘 $a$，故 $\tilde R=aR$。全纯截面曲率分子乘 $a$、分母乘 $a^2$，得 $\tilde H=H/a$。而 Ricci 收缩的逆矩阵乘 $a^{-1}$，曲率张量乘 $a$，所以 $\widetilde{\operatorname{Ric}}=\operatorname{Ric}$；也可由 $\log\det(\tilde g)=n\log a+\log\det(g)$ 验证。若 $\operatorname{Ric}=\lambda g$，则 $\widetilde{\operatorname{Ric}}=(\lambda/a)\tilde g$，故新 Einstein 常数为 $\lambda/a$。

</div>

<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

**91.5** 由积域的核等于两个核之积，取对数后为两个独立势之和，故度量呈两个球的分块对角形式，各块仅依赖自己的坐标。按 (91.1)，跨两块的曲率分量都为零。记 $A=(p+1)\|v\|^2$、$B=(q+1)\|w\|^2$，即两块方向的长度平方。球的曲率分子分别为 $-2A^2/(p+1)$ 和 $-2B^2/(q+1)$；只要 $(v,w)\ne0$，合并后
$$
              H_0(v,w)=-\frac{2A^2/(p+1)+2B^2/(q+1)}{(A+B)^2}.
$$
Ricci 张量由各块的 $-g$ 直接拼成 $-g$。若 $p\ne q$，分别只在一个块取单位向量（$A=1,B=0$ 或 $A=0,B=1$）产生不同的曲率。若 $p=q$，先取 $A=1,B=0$，再取 $A=B=1/2$，两个方向均有总长度平方 $1$，曲率分别为 $-2/(p+1)$ 与 $-1/(p+1)$，也不相同。

</div>

[返回第九十一章习题](91_curvature_of_bergman_metrics.md#习题)

## 第九十二章

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

**92.1** 用归一基 $e_j(z)=\sqrt{(j+1)/\pi}\,z^j$，得到
$$
 E(z)=\pi^{-1/2}(1,\sqrt2z,\sqrt3z^2,\ldots),\qquad
 \|E(z)\|^2=\pi^{-1}\sum_{j\ge0}(j+1)|z|^{2j}
                       =\frac1{\pi(1-|z|^2)^2}.
$$
在第零坐标非零的图中，仿射序列为 $(\sqrt2z,\sqrt3z^2,\ldots)$，Fubini–Study 势是 $\log\sum_{j\ge0}(j+1)|z|^{2j}=-2\log(1-|z|^2)$。在零点求 $\partial_z\partial_{\bar z}$ 得 $2$，即圆盘的 Bergman 度量系数。

</div>

<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

**92.2** 核展开给 $|K_D(z,w)|^2=|\langle E(z),E(w)\rangle|^2$，而对角核是各自平方范数。故 $Q_D(z,w)=1$ 时两非零向量成比例，$E(z)=\lambda E(w)$。对常数函数的基展开取值，得到 $1=\lambda\cdot1$，故 $\lambda=1$。对线性坐标函数的基展开逐一取值，这些函数平方可积且分别恢复 $z_j,w_j$，故 $z_j=w_j$ 对所有坐标成立。反过来 $z=w$ 时分子分母都是同一对角核的平方，故 $Q_D=1$。

</div>

<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

**92.3** 圆盘核 $K_\Delta(z,w)=1/[\pi(1-z\bar w)^2]$ 给 $Q_\Delta(z,w)=(1-|\phi_w(z)|^2)^2$，其中 $\phi_w$ 如 (76.1)。多圆盘的核相乘，所以
$$
 \mathscr D_{\Delta^n}(z,w)=-2\sum_{j=1}^n\log(1-|\phi_{w_j}(z_j)|^2).
$$
当 $z=0$、每个 $w_j=r$ 时，$\phi_{w_j}(0)=-r$，得到 $-2n\log(1-r^2)$。

</div>

<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

**92.4** 固定 $s>0$，在实轴上取 $a=0$、$b=\tanh s$、$c=\tanh(2s)$。由圆盘距离公式与双曲正切差公式，$\rho_\Delta(a,b)=s$、$\rho_\Delta(b,c)=s$、$\rho_\Delta(a,c)=2s$。当 $n=1$，(92.5) 给 $\mathscr D=4\log\cosh\rho_\Delta$。由于 $\cosh(2s)=2\cosh^2 s-1>\cosh^2 s$（$s>0$），
$$
 \mathscr D(a,c)=4\log\cosh(2s)>8\log\cosh s
                        =\mathscr D(a,b)+\mathscr D(b,c).
$$
这违背三角不等式，故 diastasis 本身不是路径距离。

</div>

<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

**92.5** 将 $K_{D_1\times D_2}((z_1,z_2),(w_1,w_2))=K_{D_1}(z_1,w_1)K_{D_2}(z_2,w_2)$ 代入 (92.3)，分子与两个对角核均因子化，得到 $Q_{D_1\times D_2}=Q_{D_1}Q_{D_2}$。若两者都正，取负对数给 $\mathscr D_{D_1\times D_2}=\mathscr D_{D_1}+\mathscr D_{D_2}$。若有一因子的核为零，其归一核也为零，积为零；此时左侧为 $+\infty$，右侧至少一个加数为 $+\infty$，其他加数非负。按扩展非负实数的加法理解，等式仍成立。

</div>

[返回第九十二章习题](92_bergman_projective_embedding_and_diastasis.md#习题)

## 第九十三章

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

**93.1** 在 $\nu_0$ 的归一球体积分布下，各坐标对称，所以 $B_D(|w_1|^2)(0)=\frac1n B_D(\|w\|^2)(0)$。用 (93.7) 取 $F(t)=t$，后者为 $n/(n+1)$，故结果为 $1/(n+1)$。由全纯重现，$B_D w_1(0)=0$，共轭亦为零；然而 $B_D(w_1\bar w_1)(0)>0$，与两因子变换值的乘积不同。

</div>

<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

**93.2** 基为 $e_j(w)=\sqrt{(j+1)/\pi}\,w^j$，$j\ge0$。因 $|w|^2$ 只依赖半径，角向积分使 $\langle T_{|w|^2}e_j,e_l\rangle=\int_\Delta |w|^2 e_j\bar e_l\,dV=0$ 当 $j\ne l$。在对角处积分为
$$
 \frac{j+1}{\pi}2\pi\int_0^1 r^{2j+3}\,dr=\frac{j+1}{j+2}.
$$
故算子在此基下为对角算子，特征值 $(j+1)/(j+2)$。任意向量的像范数至多原范数，所以算子范数至多 $1$；将算子作用在 $e_j$ 上，再令 $j\to\infty$，下界趋于 $1$，故范数等于 $1$（此范数没有对应的特征值 $1$）。

</div>

<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

**93.3** 若 $h$ 有界全纯，$hg$ 对任何 $g\in A^2(D)$ 都是平方可积全纯函数，因而 $P(hg)=hg$。故 $T_h$ 是乘法算子。以 (93.4) 计算，$\langle T_h k_z,k_z\rangle=(hk_z)(z)/\sqrt{K_D(z,z)}=h(z)$，即 $B_D h=h$。对任意 $g\in A^2(D)$，
$$
      \langle g,T_{\bar h}k_z\rangle
        =\langle T_hg,k_z\rangle
        =\frac{h(z)g(z)}{\sqrt{K_D(z,z)}}
        =\langle g,\overline{h(z)}k_z\rangle,
$$
最后一步用内积对第二变量共轭线性。因此 $T_{\bar h}k_z=\overline{h(z)}k_z$。

</div>

<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

**93.4** $\nu_0$ 是归一化体积分布，球 $B(0,a)$ 的体积为单位球体积乘 $a^{2n}$，故 $\nu_0(B(0,a))=a^{2n}$。用 (93.3) 的测度推前性质，$\Phi_z$ 推前 $\nu_z$ 得 $\nu_0$，所给集合就是 $B(0,a)$ 的原像，其概率恰为 $a^{2n}$，不依赖观测点 $z$。

</div>

<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

**93.5** Hartogs 延拓及零体积的删点使穿孔球的 $A^2$ 核为全球核的限制（第九十章）。因为单点不影响 Lebesgue 积分，有 $B_D f(z)=B_{\mathbb B^n} f(z)$ 对所有 $z\in D$ 成立。用 (93.5) 令 $z\to0$：对于 $\|z\|\le1/2$，分母中的模长至少为 $1/2$，密度有统一常数上界，逐点趋于常数 $n!/\pi^n$。由支配收敛，极限为 (93.7) 的 $F(t)=t$ 值 $n/(n+1)$，而 $f$ 在被删去点的连续延拓值为 $0$。故此边界点虽有连续的 $f$，却不满足集中到边界点的结论。单位球的 (93.8) 不能仅以域有界性直接推广。

</div>

[返回第九十三章习题](93_berezin_transform_and_boundary_concentration.md#习题)

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

**94.1** 当 $A=\{\alpha\}$，$m_A(x)=\alpha\cdot x$，(94.4) 等价于 $\sum_j(\beta_j+1-c\alpha_j)x_j>0$ 对任意 $x\ge0$ 非零成立。取每个坐标轴方向即得各系数严格正；反之各系数正也显然充分。原积分在多圆盘上是非负乘积，分别沿各半径积分为 $2\pi\int_0^R r_j^{2(\beta_j-c\alpha_j)+1}\,dr_j$，有限当且仅当 $2(\beta_j-c\alpha_j)+1>-1$，即题述不等式。等号时该因子积分为 $\int_0^R r^{-1}\,dr=+\infty$；其他因子积分严格正，故原积分也发散。

</div>

<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

**94.2** 此时 $m_A(x)=\min_j a_jx_j$。对非负方向有 $x_j\ge m_A(x)/a_j$，故
$$
             (\beta+\mathbf1)\cdot x
                    \ge\left(\sum_j\frac{\beta_j+1}{a_j}\right)m_A(x).
$$
在 $x_j=1/a_j$ 处取等；若 $m_A(x)=0$、$x\ne0$，左侧仍严格正。因此 (94.4) 恰要求 $c<\sum_j(\beta_j+1)/a_j$。特别地 $\beta=0$ 时，临界值为 $\sum_j1/a_j$，临界等号处由定理知发散。

</div>

<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

**94.3** 在单纯形 $x+y=1$、$x,y\ge0$ 上，$m_A(x,y)=\min(2x,1,3(1-x))$ 不超过 $1$。若 $1/2\le x\le2/3$，则后两种约束 $2x\ge1$ 与 $3(1-x)\ge1$ 均满足，故最小值恰为 $1$。由 (94.5)，$c_0=1$。不加入交叉单项式时，对 $A_0=\{(2,0),(0,3)\}$，(94.6) 给阈值 $1/2+1/3=5/6$，因此加入 $|z_1z_2|^2$ 确实提高了临界值。

</div>

<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

**94.4** 权的指标为 $\alpha=(1,1)$，分子 $|z_2|^4$ 对应 $\beta=(0,2)$。在方向 $(x,x)$ 上，(94.4) 只要求 $4x>2cx$，即 $c<2$。真正的条件由 94.1 的解得 $1>c$ 和 $3>c$，合并只有 $c<1$。例如 $c=3/2$，对角方向满足严格衰减，但沿 $(1,0)$ 有 $(\beta+\mathbf1)\cdot(1,0)=1<3/2$，故不可积。直接积分的第一个半径因子是 $\int_0^R r_1^{1-2c}\,dr_1=\int_0^R r_1^{-2}\,dr_1=+\infty$，吻合方向判据。

</div>

<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

**94.5** 对每个 $z$，生成平方模之和在加入新项后不减，故对 $c>0$，$e^{-c\varphi_{A'}}\le e^{-c\varphi_A}$ 几乎处处成立。只要后者可积，前者必可积，故阈值不减。另一方面 $m_{A'}(x)\le m_A(x)$，所以在固定单纯形上的最大值满足 $M'\le M$。若两个集合均不含零，$M,M'>0$，从 (94.5) 得 $1/M'\ge1/M$。若 $0\in A'$，则 $M'=0$，权在原点邻域有界，阈值为 $+\infty$；若 $0\in A$，也有 $0\in A'$，两阈值皆为 $+\infty$。

</div>

[返回第九十四章习题](94_monomial_singularities_and_integrability_thresholds.md#习题)

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

**95.1** $P(A)=\{(x,y):x\ge0,y\ge0,x/2+y/3\ge1\}$：线段连接 $(2,0)$ 与 $(0,3)$，加上非负正交锥即得到这一上方区域。对 $(p,q)$，平移格点 $(p+1,q+1)$ 的坐标都正，故 (95.3) 恰要求 $(p+1)/2+(q+1)/3>c$。在 $c=5/6$ 时，$(0,0)$ 恰为等号被排除，所有其他非负整指标都严格满足条件，所以理想是 $(z_1,z_2)$。在 $c=1/2$ 时连常数指标都严格满足不等式，由向上闭性，理想是整个局部环。

</div>

<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

**95.2** 指标 $\alpha=(3,2)$，由 95.3 节的主单项式公式，理想生成元为 $z_1^{\lfloor3c\rfloor}z_2^{\lfloor2c\rfloor}$。取 $c=1/2$ 得 $(z_1z_2)$；取 $c=2/3$ 得 $(z_1^2 z_2)$；取 $c=1$ 得 $(z_1^3 z_2^2)$。例如 $c=2/3$ 时第一坐标要求 $\beta_1+1>2$，不能取 $\beta_1=1$，必须 $\beta_1\ge2$，符合取整公式。

</div>

<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

**95.3** 由 94.2 的解取全部 $a_j=1$，单项式合格当且仅当 $|\beta|+n>c$，其中 $|\beta|=\sum_j\beta_j$。因为 $|\beta|$ 为非负整数，等价于 $|\beta|\ge \max(0,\lfloor c-n\rfloor+1)$。设 $k$ 为右侧整数。全部次数不小于 $k$ 的单项式由次数恰为 $k$ 的单项式生成，而后者正是极大理想 $\mathfrak m=(z_1,\ldots,z_n)$ 的 $k$ 次幂生成元。由定理 95.1，$\mathcal J(c\varphi_A)_0=\mathfrak m^k$。$k=0$ 时按约定 $\mathfrak m^0$ 为整个环。

</div>

<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

**95.4** 在 $c=4/3$ 时，单项式 $z_1$ 与 $z_2$ 的判据左侧分别为 $4/3$、$7/6$，均不严格超过 $c$。若 $z_1-z_2$ 合格，定理 95.1 证明中的角向平方积分会要求其所有非零系数项各自合格，矛盾。实际上两个单项式在独立角坐标上正交，角积分使交叉项消失，而非抵消正的平方项。$z_1^2$ 与 $z_2^2$ 的判据左侧为 $11/6$ 和 $3/2$，都严格大于 $4/3$，因此它们的和合格。

</div>

<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

**95.5** 在固定局部小多圆盘上，生成平方模的和 $\sum_\alpha|z^\alpha|^2$ 有有限上界 $C\ge1$。故几乎处处
$$
   |f|^2 e^{-c_1\varphi_A}
       = |f|^2 e^{-c_2\varphi_A} e^{(c_2-c_1)\varphi_A}
       \le C^{c_2-c_1}|f|^2 e^{-c_2\varphi_A}.
$$
于是 $c_2$ 时可积必导致 $c_1$ 时可积。对于 $0<c_1\le c_2$，亦可用 (95.3) 的支撑不等式解释：$m_A(x)\ge0$ 对 $x\ge0$，故 $\beta+\mathbf1$ 若满足对应 $c_2$ 的全部严格不等式，则也满足 $c_1$ 的；定理 95.1 将此单项式包含推广为理想包含。$c_1=0$ 时理想为整个局部环，包含显然。

</div>

[返回第九十五章习题](95_monomial_multiplier_ideals_and_newton_polyhedra.md#习题)

## 第九十六章

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

**96.1** 恒等映射的 Jacobian 为 $1$，故各 $k_i=0$。给定主单项式 $F=w^m$ 时，(96.1) 的生成函数余项为常数 $1$；$f=w^a$ 也满足 (96.2)，其中 $g=1$。因此 (96.3) 变成 $a_i+1>cm_i$ 对所有坐标成立。这就是 (94.4) 在单指标集上的条件：每个轴向指数均严格大于积分临界值。

</div>

<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

**96.2** 直接计算
$$
 \det\frac{\partial(z_1,z_2,z_3)}{\partial(t,v,s)}
      =\det\begin{pmatrix}1&0&0\\v&t&0\\s&0&t\end{pmatrix}=t^2 .
$$
所有二次单项式均带因子 $t^2$，除去 $t^2$ 后 $z_1^2$ 对应余项 $1$，故无共同零点。其余爆破图同理。$f=1$ 时 $a=0,m=2,k=2$，故 (96.3) 给 $c<(2+1)/2=3/2$，临界值为 $3/2$。

</div>

<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

**96.3** 权由次数为 $1$ 的所有线性坐标生成，故 96.3 节的点爆破计算给 $m=1,k=n-1$。分子全纯函数若最低非零齐次项次数为 $\ell$，它在各图的例外方向上至少有 $t^\ell$ 因子，且在某个齐次项不消失的方向恰有此阶。因而 $c<\ell+n$ 时所有图均满足判据而可积；$c\ge\ell+n$ 时至少在那个一般方向违反严格不等式而发散。故临界值为 $\ell+n$。

</div>

<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

**96.4** (96.3) 要求 $a+k+1=4>5c$，即 $c<4/5$。判据在 $c=4/5$ 时变成等号，(96.5) 的奇性因子为 $|w|^{2(1+2-5(4/5))}=|w|^{-2}$，角积分后半径积分为 $2\pi\int_0^r\rho^{-1}\,d\rho=+\infty$。其他变量可选在残余因子非零处的小邻域，故不能消除这个发散。

</div>

<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

**96.5** 主单项式判据分别要求 $1>c$，故奇异指数为 $1$。在爆破的一个图 $z_1=t,z_2=tv$ 中，$F=t^2v$，Jacobian 为 $t$；例外因子 $t=0$ 有 $m=2,k=1$，其比值 $(k+1)/m=1$。严格变换 $v=0$ 有 $m=1,k=0$，比值也为 $1$。另一个图交换两个原坐标，给另一条严格变换同样的比值，且两条严格变换分别与例外除子正规交叉。三者比值最小为 $1$，仍是直接积分所得结果。

</div>

[返回第九十六章习题](96_integrability_under_normal_crossing_modifications.md#习题)

## 第九十七章

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

**97.1** 复 Jacobian 为 $\det\begin{pmatrix}1&0\\v&u\end{pmatrix}=u$。代入方程得 $F=u^2(v^2-u)$，严格变换方程 $v^2-u=0$ 对 $u$ 的偏导恒为 $-1$，故其自身光滑。原点处微分为 $-du$，切空间为 $du=0$，恰是例外除子 $u=0$ 的切空间。因此两者相切而非横交。

</div>

<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

**97.2** 代入 $u=ts,v=t$ 后原坐标为 $x=ts,y=t^2s$，所以
$$
      J=\det\begin{pmatrix}s&t\\2ts&t^2\end{pmatrix}
             =s t^2-2t^2 s=-t^2s .
$$
代入 $F$ 得 $t^4s^2-t^3s^3=t^3s^2(t-s)$。三个分支 $t=0$、$s=0$、$t-s=0$ 在原点都光滑且各自切线不同，尽管两两横交，但只有两个复坐标方向，不可能使三个不同的局部超平面同时对应三个坐标超平面。故此处不是简单正规交叉。

</div>

<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

**97.3** 取 $s=\lambda,t=\lambda\mu$，得到 $x=\lambda^2\mu,y=\lambda^3\mu^2$。方程变为
$$
               F=\lambda^6\mu^4-\lambda^6\mu^3
                          =\lambda^6\mu^3(\mu-1).
$$
对新变量求导的行列式为
$$
 \det\begin{pmatrix}
  2\lambda\mu & \lambda^2\\
  3\lambda^2\mu^2 &2\lambda^3\mu
 \end{pmatrix}=4\lambda^4\mu^2-3\lambda^4\mu^2=\lambda^4\mu^2 .
$$
第三例外除子为 $\lambda=0$，第二例外除子的严格变换是 $\mu=0$，原曲线严格变换是 $\mu=1$。后两个分支分别横交于 $\lambda=0$ 上不同的点；每个交点有两个独立的局部坐标，故为正规交叉。

</div>

<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

**97.4** 在第一次爆破的一般点，由 $x=u,y=uv$ 得 $x^p y^q=u^{p+q}v^q$，所以沿 $E_1$ 的消失阶为 $p+q$。在第二次爆破的一般点，由 $x=ts,y=t^2s$，沿 $E_2$ 的阶为 $p+2q$。由 (97.3)，$x^p y^q=\lambda^{2p+3q}\mu^{p+q}$，故沿 $E_3$ 阶为 $2p+3q$。原曲线严格变换的一般点有 $x,y\ne0$，这个因子的分子阶为 $0$。根据 (96.3)，临界值为
$$
      \min\left\{\frac{p+q+2}{2},\
                 \frac{p+2q+3}{3},\
                 \frac{2p+3q+5}{6},\ 1\right\}
       =\min\{(2p+3q+5)/6,\ 1\}.
$$
此处第一与第二候选值总不小于 $1$，临界本身因等号而不合格。若 $p=q=0$，得 $5/6$；若 $p+q\ge1$，$2p+3q+5\ge7>6$，临界值就是 $1$。

</div>

<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

**97.5** 当 $c<5/6$ 时，(97.5) 表明常数 $1$ 合格，理想便为整个环。若 $5/6\le c<1$，任何原点值非零的全纯芽由局部正常数下界和 (97.5) 不可积，故理想包含于 $(x,y)$。另一方面，97.4 的解证明 $x$ 和 $y$ 作为分子均具有临界值 $1$，所以当 $c<1$ 时它们都合格。利用乘子理想性质，$(x,y)$ 包含于该理想。双向包含得到所需结论。

</div>

[返回第九十七章习题](97_cusp_resolution_and_singular_exponents.md#习题)

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

**98.1** Hessian 是 $\operatorname{diag}(a_1,\ldots,a_n)$，所以 (98.3) 给 $\mu_u=(n-1)!\pi^{-n}(\sum_j a_j)dV$，(84.2) 给 $\mathrm{MA}(u)=n!\pi^{-n}(\prod_j a_j)dV$。当 $n\ge2$ 恰有一个正系数时，迹严格正而行列式为零，因此迹测度具有严格正密度，而 Monge–Ampère 测度恒为零。

</div>

<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

**98.2** 这里 $f(t)=t^m$、$f'(t)=mt^{m-1}$。由 (98.4)，迹质量为 $R^{2n}m(R^2)^{m-1}=mR^{2n+2m-2}$，除以 $R^{2n-2}$ 后得到 $mR^{2m}$。因 $m\ge1$，当 $R\downarrow0$ 时该归一化比值趋于零。

</div>

<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

**98.3** 原点外 $f(t)=\log t$，径向特征值为 $0$，其余 $n-1$ 个为 $1/t$，迹为 $(n-1)/\|z\|^2$。故 (98.3) 给密度 $(n-1)!(n-1)/(\pi^n\|z\|^2)$。用实维 $2n$ 的球面面积 $2\pi^n/(n-1)!$，穿孔球中的质量是
$$
   2(n-1)\int_0^R r^{2n-3}\,dr=R^{2n-2}.
$$
积分有限，因为 $n\ge2$。这正好等于整个球的迹质量 (98.5)，所以不存在来自原点的额外质量。

</div>

<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

**98.4** 由线性和一变量公式，$\mathcal D u=a[z_1=0]+b[z_2=0]$。每条超平面上的 $\beta^{n-1}$ 在半径 $R$ 球的相应超平面截面中都有质量 $R^{2n-2}$，因为限制是标准 $\mathbb C^{n-1}$ 体积乘 $(n-1)!/\pi^{n-1}$。故 $\mu_u(B(0,R))=(a+b)R^{2n-2}$，归一化比值恒为 $a+b$。超平面的交集不需要另加质量，因为这是两个流的线性和，不是它们的外积。

</div>

<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

**98.5** 本章已证明两种势的归一化迹质量比值都是 $1$。然而 $u$ 的权 $e^{-cu}=\|z\|^{-2c}$ 在原点附近的积分为正常数乘 $\int_0^Rr^{2n-1-2c}\,dr$，恰在 $c<n$ 时有限。对 $v$，权是 $|z_1|^{-2c}$，其在多圆盘上只要求第一坐标半径积分 $\int_0^R r^{1-2c}\,dr$ 有限，即 $c<1$；其他坐标仅提供有限正体积。两者阈值分别为 $n$ 与 $1$，$n\ge2$ 时不同。因此归一化迹质量不能唯一决定负指数权的局部可积阈值。

</div>

[返回第九十八章习题](98_positive_currents_and_logarithmic_trace_mass.md#习题)

## 第九十九章

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

**99.1** 因 $A$ 是单位，$\log|A|^2$ 是局部 pluriharmonic，二阶混合导数为零。由 (99.1)，$\mathcal D\log|F|^2=2[x=0]+3[y=0]$。因此任给紧支撑 $(1,1)$ 形式 $\eta$，配对值为 $2\int_{\{x=0\}}\eta|_{x=0}+3\int_{\{y=0\}}\eta|_{y=0}$，两个复曲线均采用复定向。不需要在轴的交点再加流，因为公式线性来自对数因子相加。

</div>

<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

**99.2** 点爆破的例外曲线 $E\simeq\mathbb P^1$ 全被 $\pi$ 映到原点。取任意原空间的紧支撑 $(1,1)$ 测试形式 $\eta$，其在 $E$ 上的拉回 $\pi^*\eta|_E$ 经由常值映射 $\pi|_E$，因此在任意切向量上都为零。由 (99.2)，$\langle\pi_*[E],\eta\rangle=\int_E\pi^*\eta=0$ 对全部测试形式成立，所以推前为零流。

</div>

<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

**99.3** 在图 $x=t,y=tv$ 中，$F=t^2v$，故对数流为 $2[t=0]+[v=0]$。另一图 $y=t,x=tv$ 同样给这两个项；拼合后为 $2[E]+[V_x']+[V_y']$，其中 $E$ 是例外曲线，$V_x',V_y'$ 分别为两条坐标轴的严格变换。例外项推前为零（上一题）；两条严格变换在原点外分别同构于对应轴的去点部分，且删去的点不影响曲面积分。由 (99.3)，最终推前为 $[x=0]+[y=0]$，与直接用 $\log|xy|^2=\log|x|^2+\log|y|^2$ 计算的公式一致。

</div>

<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

**99.4** 第三次点爆破给 $E_3$ 的方程重数 $m_3=6$，Jacobian 阶 $k_3=4$。在解消图中按 (96.3) 可积的严格条件是 $5>6c$，候选值为 $5/6$，小于所有其他分支的候选值 $1$，所以决定尖点的奇异指数。在修改空间中它还作为系数为 $6$ 的积分流 $6[E_3]$ 出现在 $\mathcal D\log|F\circ\pi|^2$ 中；但 $\pi|_{E_3}$ 映到原点，因此拉回的 $(1,1)$ 测试形式在该曲线上恒为零，$\pi_*[E_3]=0$。所以它不成为原空间尖点曲线之外的额外除子流。

</div>

<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

**99.5** 对 $t=|F|^2\in(0,1]$，由 $e^x\ge x$ 对 $x\ge0$，取 $x=-c\log t$ 得 $-\log t\le c^{-1}t^{-c}$。假设右侧在给定小邻域可积，因而负对数部分也可积；对 $t>1$，全纯函数在任意相对紧子集上有界，所以 $\log^+t$ 也可积。零集为零测，故 $\log|F|^2$ 在任意相对紧子集上局部可积。这样才能通过积分与测试形式定义其零次流，并对它使用分布意义的 $\mathcal D$，使 (99.3) 左端有意义；修改空间上相应的局部可积性则来自正规交叉表达。

</div>

[返回第九十九章习题](99_poincare_lelong_via_explicit_modifications.md#习题)

## 第一百章

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

**100.1** 球面 $S_r$ 的切空间上，$t=\|z\|^2$ 是常数 $r^2$，故 $dt|_{S_r}=0$。因 $dt=\partial t+\bar\partial t$，两者的切向拉回互为负值，因而
$$
 (\partial t\wedge\bar\partial t)|_{S_r}
          =-(\partial t|_{S_r})\wedge(\partial t|_{S_r})=0.
$$
将这个结果代回 (100.1)，第一项只剩 $r^{-2}\beta|_{S_r}$。同理 $d^c\log t=t^{-1}d^ct$ 的拉回为 $r^{-2}d^ct|_{S_r}$。这些是切向形式的等式，并不适用于带法向分量的任意向量。

</div>

<div data-mb-solution="ch100-ex02-answer" data-mb-for="ch100-ex02">

**100.2** $\beta^n=(n!/\pi^n)dV$，故 $M_\beta(r)=r^{2n}$，归一化质量为 $r^2$，两半径之差 $r_2^2-r_1^2$。在非零点，$\alpha$ 有 $n-1$ 个特征值 $1/t$ 和一个零特征值，以酉对角化的标准因子计算 $\beta\wedge\alpha^{n-1}$，只有 $\beta$ 贡献径向因子的项非零，因此密度为 $(n-1)!/(\pi^n t^{n-1})$。其环域积分为
$$
  \frac{(n-1)!}{\pi^n}\frac{2\pi^n}{(n-1)!}
          \int_{r_1}^{r_2}r^{2n-1}r^{-2n+2}\,dr
             =2\int_{r_1}^{r_2}r\,dr=r_2^2-r_1^2,
$$
与 (100.4) 一致。

</div>

<div data-mb-solution="ch100-ex03-answer" data-mb-for="ch100-ex03">

**100.3** 在任意点附近，光滑形式的迹密度有界，故存在局部常数 $C$ 使 $M_T(r)\le C r^{2n}$ 对充分小的 $r$ 成立。于是 $0\le M_T(r)/r^{2n-2}\le Cr^2\to0$。由 (100.6)，该点的 Lelong 数为零。

</div>

<div data-mb-solution="ch100-ex04-answer" data-mb-for="ch100-ex04">

**100.4** 迹测度对流线性，故 $M_{aT+bS}(r)=aM_T(r)+bM_S(r)$。除以共同归一化因子并令 $r\downarrow0$，三个有限极限由定理 100.1 保证存在，得到线性公式。若 $T-S$ 也是正流，它因两流均闭而闭，故 $\nu(T-S,0)\ge0$；将 $T=S+(T-S)$ 代入加法公式即得 $\nu(T,0)\ge\nu(S,0)$。

</div>

<div data-mb-solution="ch100-ex05-answer" data-mb-for="ch100-ex05">

**100.5** 若迹测度在点 $0$ 处有原子质量 $a>0$，则每个 $B_r$ 的质量均至少为 $a$。当 $n\ge2$，$a/r^{2n-2}\to+\infty$，这与定理 100.1 所推出的 Lelong 数有限矛盾。因此不能有正原子。$n=1$ 时归一化因子为 $1$，从测度的从上连续性可知 $\nu(T,0)=\lim_{r\downarrow0}\mu_T(B_r)=\mu_T(\{0\})$，此处有限正值允许，例如 $T=\mathcal D\log|z|^2=\delta_0$，其 Lelong 数为 $1$。

</div>

[返回第一百章习题](100_lelong_numbers_and_radial_mass_monotonicity.md#习题)

## 第一百零一章

<div data-mb-solution="ch101-ex01-answer" data-mb-for="ch101-ex01">

**101.1** 在球面 $z=r\xi$ 上，$\|z\|^2=r^2$，所以 $u$ 恒为 $f(r^2)$，归一化测度下的均值即 $m_u(r)=f(r^2)$。求导得 $m_u'(r)=2rf'(r^2)$。另一方面 (98.4) 给 $M_u(r)=r^{2n}f'(r^2)$，代入 (101.1) 的右侧，得到 $2rf'(r^2)$，吻合。

</div>

<div data-mb-solution="ch101-ex02-answer" data-mb-for="ch101-ex02">

**101.2** 由 (98.5)，迹质量为 $r^{2n-2}$，故归一化质量恒为 $1$，Lelong 数为 $1$。同时在半径 $r$ 球面上 $u=\log r^2$ 恒定，因此 $m_u(r)/\log r^2=1$，与 (101.3) 一致。若误用 $\log r$ 作为分母，这个模型会给出 $2$；所以公式的因子来自 $u=\log\|z\|^2$ 而非 $\log\|z\|$ 的归一化。

</div>

<div data-mb-solution="ch101-ex03-answer" data-mb-for="ch101-ex03">

**101.3** $y^2-x^3$ 的最低齐次项为 $y^2$，消失阶为 $2$；$\log|x|^4=\log|x^2|^2$，其全纯函数同样消失阶为 $2$。故由 (101.4) 两者 Lelong 数都是 $2$。但尖点势由 (97.5) 得可积阈值为 $5/6$；主单项式势 $\log|x|^4$ 对应 $\alpha=(2,0)$，由 (96.3) 或 94.1 的解得 $|x|^{-4c}$ 恰在 $c<1/2$ 时可积，阈值为 $1/2$。Lelong 数相同而奇异指数不同。

</div>

<div data-mb-solution="ch101-ex04-answer" data-mb-for="ch101-ex04">

**101.4** 在小球的几乎处处半径上对 $u\le v+C$ 取平均，有 $m_u(r)\le m_v(r)+C$。两者采用 101.2 节的连续代表，所以不等式在全部较小的正半径上保持。因 $0<r<1$，除以负数 $\log r^2$ 时不等号反向，得到 $m_u(r)/\log r^2\ge m_v(r)/\log r^2+C/\log r^2$。令 $r\downarrow0$ 并用 (101.3)，常数项趋零，便得 $\nu(u,0)\ge\nu(v,0)$。

</div>

<div data-mb-solution="ch101-ex05-answer" data-mb-for="ch101-ex05">

**101.5** 同一有限生成理想意味着在芽意义下有全纯系数矩阵 $A,B$ 使 $F=A G$、$G=B F$（写成列向量）。在一个共同足够小的邻域内，这些等式成立，各矩阵系数有界，故其算子范数分别有有限上界；取正常数 $C_1,C_2\ge1$ 使 $\|F(z)\|^2\le C_1\|G(z)\|^2$、$\|G(z)\|^2\le C_2\|F(z)\|^2$。共同零集显然相同；在其补集上取对数得 $-\log C_2\le\varphi_F-\varphi_G\le\log C_1$。两势均为局部可积 psh，共同零集零测，故在几乎处处球面上的均值之差也有统一界。由 (101.3)，这个有界差除以 $\log r^2$ 后趋零，从而 Lelong 数相等。

</div>

[返回第一百零一章习题](101_lelong_jensen_spherical_means_and_analytic_order.md#习题)

## 第一百零二章

<div data-mb-solution="ch102-ex01-answer" data-mb-for="ch102-ex01">

**102.1** 设紧球的总质量为 $M<\infty$。固定 $m\ge1$，任取 $N$ 个两两不同的球面，各有质量至少 $1/m$，它们不交，所以并集质量至少为 $N/m$ 而不超过 $M$，故 $N\le mM$。因此符合该阈值的球面至多 $\lfloor mM\rfloor$ 个。任意正球面质量都至少大于某个 $1/m$，全部正质量球面是上述各有限集合的可数并，故至多可数。

</div>

<div data-mb-solution="ch102-ex02-answer" data-mb-for="ch102-ex02">

**102.2** 对 $K$，取 $r>0$ 和紧集 $L\Subset D$ 使 $\overline B(a,r)\subset L$ 对全部 $a\in K$ 成立。由 (100.5)，$0\le\nu(T_j,a)\le r^{2-2n}\mu_j(L)$。按照 102.1 节，$\mu_j$ 局部弱收敛到零测度，由 (102.1) 得 $\limsup_j\mu_j(L)\le0$，于是右侧趋零。对 $a$ 取上确界即得所需一致收敛。

</div>

<div data-mb-solution="ch102-ex03-answer" data-mb-for="ch102-ex03">

**102.3** 若 $a_1\ne0$，势 $\log|z_1|^2$ 在 $a$ 的邻域为 pluriharmonic，所以对应流在那里为零，Lelong 数为零。若 $a_1=0$，平移到 $a$ 时势仍为同一个超平面对数模型，且标准迹测度在其半径 $r$ 小球中的质量为 $r^{2n-2}$，故 Lelong 数为 $1$。因此 $0<c\le1$ 时，$E_c$ 是相应的坐标超平面与域的交；$c>1$ 时，$E_c=\varnothing$。

</div>

<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

**102.4** 将 $r^2=j^{-2\gamma}$ 代入，归一化质量为
$$
                    \frac{j^{-2\gamma}}{j^{-2\gamma}+j^{-1}}
                              =\frac1{1+j^{2\gamma-1}}.
$$
若 $\gamma<1/2$，指数 $2\gamma-1<0$，极限是 $1$；若 $\gamma=1/2$，所有项恒为 $1/2$；若 $\gamma>1/2$，分母趋于无穷大，极限为 $0$。因此同时改变平滑尺度与观测半径时，不存在一个与二者比例无关的极限。

</div>

<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

**102.5** 因 $\nu(T_j,a_j)\ge c$，其上极限也至少为 $c$，而定理 102.1 说明该上极限不超过 $\nu(T,a)$。所以 $\nu(T,a)\ge c$，即 $a\in E_c(T)$。取 $T_j=T$ 时，任意一列属于 $E_c(T)$ 且在域内收敛的点仍以 $E_c(T)$ 内一点为极限。在域的度量拓扑下，序列闭性等价于闭性，故得相对闭集的结论。

</div>

[返回第一百零二章习题](102_lelong_upper_semicontinuity_and_weak_limits.md#习题)

## 第一百零三章

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

**103.1** 势在半径 $r$ 球面上是常数 $a\log r^2+b$，故 $U(r)=a\log r^2+b$。令 $s=\log r^2$，得 $G(s)=as+b$，为斜率 $a>0$ 的仿射凸函数。其最大值的对数增长率为 $\lim_{r\downarrow0}U(r)/\log r^2=a$。另一方面 $\mu_u=a\mu_{\log\|z\|^2}$，根据 (98.5) Lelong 数为 $a$，因此 (103.3) 也吻合。

</div>

<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

**103.2** 两个超平面对数模型分别有 Lelong 数 $1$ 和 $3$（由线性性与归一化）。故 (103.4) 给 $\nu(\max(u,v),0)=\min(1,3)=1$，而第一百章的加法公式给 $\nu(u+v,0)=4$。有限最大值在交汇处选择衰减较慢的势，因此最低对数增长由较小系数决定；相加是流的线性加法，因此两个系数相加。

</div>

<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

**103.3** 对充分小的 $z$，$\|\Phi(z)\|=(|z_1|^4+|z_2|^6)^{1/2}\le\sqrt2\|z\|^2$，所以可取 $m=2$。目标势 $u=\log\|w\|^2$ 的 Lelong 数为 $1$。由 (103.5)，$\nu(u\circ\Phi,0)\ge2$。直接计算，$u\circ\Phi=\log(|z_1|^4+|z_2|^6)$ 的生成函数为 $z_1^2$、$z_2^3$，最低消失阶为 $2$，故由 (101.4) 真实值恰为 $2$，达到下界。

</div>

<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

**103.4** $u=\log|w_2|^2$ 的 Lelong 数仍是 $1$，而 $\Phi$ 的整体消失阶估计允许 $m=2$，故 (103.5) 仅给下界 $2$。但复合势是 $u\circ\Phi=\log|z_2^3|^2=3\log|z_2|^2$，其 Lelong 数由消失阶或线性性得 $3>2$。这是因为映射第二个分量的消失阶高于确定整体上界的第一分量。

</div>

<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

**103.5** 若在小邻域内 $|u-v|\le C$ 几乎处处，则极坐标 Fubini 给 $|m_u(r)-m_v(r)|\le C$ 对几乎处处半径成立，连续代表上也成立。除以 $\log r^2$ 后差的绝对值不超过 $C/|\log r^2|\to0$，利用 (101.3)，得到 $\nu(u,0)=\nu(v,0)$。若 $A$ 是局部全纯单位，则 $\log|A F|^2=\log|F|^2+\log|A|^2$，后一项在充分小邻域有界；零集外等式成立，零集零测。因此以上有界差结论直接适用，乘单位不改变 Lelong 数。

</div>

[返回第一百零三章习题](103_radial_suprema_and_lelong_comparison.md#习题)

## 第一百零四章

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

**104.1** 当 $j=0$，积分按定义是 $V$。设 $j\ge1$，则与 $j-1$ 的混合积分之差为
$$
     \int_X\mathcal D\varphi\wedge\omega_\varphi^{j-1}\wedge\omega^{n-j}.
$$
因为 $\omega_\varphi,\omega$ 闭，被积形式是 $d((4\pi)^{-1}d^c\varphi\wedge\omega_\varphi^{j-1}\wedge\omega^{n-j})$。紧致无边界流形上的 Stokes 使该差为零。逐项归纳便得所有混合积分等于 $V$。

</div>

<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

**104.2** 当 $n=1$，$\omega_\varphi=\omega_\psi$ 等价于 $\mathcal D(\varphi-\psi)=0$，即差为实 pluriharmonic 函数。在紧连通流形上，这意味着差为常数；或用 (104.3) 中的 $T=\omega_\varphi^0\wedge\omega_\psi^0=1$，得到 $\int_X i\partial w\wedge\bar\partial w=0$，从非负密度积分零而知 $dw=0$，同样得到常数。此时 Monge–Ampère 是一次外积，不需要展开高幂之差。

</div>

<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

**104.3** 对方程取全域积分，利用 (104.1) 得 $V=\int_X\omega_\varphi^n=\int_X h\,\omega^n$，即必要条件。若 $h$ 是常数，此式成为 $V=hV$；由于 $V>0$，须有 $h=1$。此时 $\varphi=0$ 是解；任意另一解由定理 104.1 仅与零势相差常数。加上 $\int_X\varphi\,\omega^n=0$ 后，常数只能为零。

</div>

<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

**104.4** 由总质量条件，$e^C\int_Xe^F\omega^n=V$，其中积分严格正有限。所以
$$
                  C=\log V-\log\int_X e^F\omega^n
$$
唯一。若存在两个解 $\varphi,\psi$，均给相同的 $\omega_\varphi^n=\omega_\psi^n=e^{F+C}\omega^n$，定理 104.1 使它们差为常数。若两者都零平均，则该常数乘 $V$ 的积分为零，故两势相等。

</div>

<div data-mb-solution="ch104-ex05-answer" data-mb-for="ch104-ex05">

**104.5** 由 Ricci 差的公式，$\mathcal D\log(\omega_\varphi^n/\omega_\psi^n)=0$。对数为紧连通流形上的光滑实 pluriharmonic 函数，故为常数，即 $\omega_\varphi^n=A\omega_\psi^n$ 对一个 $A>0$ 成立。由 (104.1) 两边总体积均为 $V$，所以 $A=1$，再用定理 104.1 推出 $\varphi-\psi$ 为常数。

</div>

[返回第一百零四章习题](104_compact_kahler_monge_ampere_and_calabi_uniqueness.md#习题)

## 第一百零五章

<div data-mb-solution="ch105-ex01-answer" data-mb-for="ch105-ex01">

**105.1** $n=1$ 时，(105.1) 化成
$$
 \begin{aligned}
 E(\varphi)&=\frac1{2V}\left(\int_X\varphi\,\omega
                               +\int_X\varphi\,(\omega+\mathcal D\varphi)\right)\\
       &=\frac1V\int_X\varphi\,\omega+\frac1{2V}\int_X\varphi\,\mathcal D\varphi.
 \end{aligned}
$$
用 (104.3) 的积分分部，后一项等于 $-(4\pi V)^{-1}\int_X i\partial\varphi\wedge\bar\partial\varphi$，而积分非负，于是得到所需形式。

</div>

<div data-mb-solution="ch105-ex02-answer" data-mb-for="ch105-ex02">

**105.2** 在充分小的 $|t|$ 区间，势 $\varphi+th$ 仍严格正，$\omega_t=\omega_\varphi+t\mathcal Dh$，而能量依 (105.1) 其实是有限次多项式函数。由 (105.2) 其一阶导在 $0$ 为 $V^{-1}\int_Xh\,\omega_\varphi^n$，由 (105.3) 二阶导为 $-(ni/(2\pi V))\int_X\partial h\wedge\bar\partial h\wedge\omega_\varphi^{n-1}$。故
$$
 E(\varphi+th)=E(\varphi)+\frac tV\int_Xh\,\omega_\varphi^n
       -\frac{nt^2}{4\pi V}\int_Xi\partial h\wedge\bar\partial h
                                         \wedge\omega_\varphi^{n-1}
       +O(t^3).
$$

</div>

<div data-mb-solution="ch105-ex03-answer" data-mb-for="ch105-ex03">

**105.3** (105.4) 将能量差夹在两个以总质量为 $V$ 的正体积形式对 $\psi-\varphi$ 的平均之间，每个平均的绝对值至多为 $\|\psi-\varphi\|_\infty$。因此绝对能量差也至多为此数。若 $\psi=\varphi+c$，$c\ne0$，则由能量的常数平移性质，$E(\psi)-E(\varphi)=c$，故不等式两侧绝对值都恰为 $|c|$。因此 Lipschitz 常数 $1$ 不能减小。

</div>

<div data-mb-solution="ch105-ex04-answer" data-mb-for="ch105-ex04">

**105.4** 当 $\Omega=\omega^n$，零势给 $\omega_0^n=\Omega$，所以由 105.3 节的变分等价，是全局极大点且 $\mathcal F_\Omega(0)=E(0)=0$。任意常数势也给相同值，因为加入常数不改变泛函。若某个势非常数，则沿从零势到它的直线由 (105.3) 得严格凹性，且零势的一阶变分为零，故在该势的泛函值严格小于 $0$。于是最大值为 $0$ 且极大点集合恰为常数势。

</div>

<div data-mb-solution="ch105-ex05-answer" data-mb-for="ch105-ex05">

**105.5** 对任意常数 $c$，$\omega_{\varphi+c}=\omega_\varphi$，因此所有常数平移仍在 $\mathcal H_\omega$。根据 (105.1) 的平移性质和线性积分，
$$
 \mathcal F_\Omega(\varphi+c)=\mathcal F_\Omega(\varphi)
                               +c\left(1-\frac1V\int_X\Omega\right).
$$
当括号内的常数非零，取 $c$ 使该增量严格正，且绝对值任意大。因此任意势都存在泛函值更大的常数平移，不能成为全局极大点。也就是说，变分问题自动体现了 Monge–Ampère 方程的总体积兼容条件。

</div>

[返回第一百零五章习题](105_aubin_mabuchi_energy_and_variational_equation.md#习题)

## 第一百零六章

<div data-mb-solution="ch106-ex01-answer" data-mb-for="ch106-ex01">

**106.1** 因 $c(t)$ 与空间无关，$\omega_{\varphi_t}=\omega_{\varphi_0}$ 始终不变，$\partial\dot\varphi_t=0$，$\ddot\varphi_t=c''(t)$。所以 (106.5) 等价于 $c''(t)=0$，即 $c$ 是时间仿射函数。速度平方为 $V^{-1}\int_X(c'(t))^2\omega_{\varphi_0}^n=(c'(t))^2$；当该路径为测地线时 $c'$ 为常数，故速度平方也恒定。

</div>

<div data-mb-solution="ch106-ex02-answer" data-mb-for="ch106-ex02">

**106.2** 直线路径有 $\dot\varphi_t=\psi-\varphi$ 和 $\ddot\varphi_t=0$。要满足 (106.5)，必须且只需 $|\partial(\psi-\varphi)|_{g_t}^2=0$。由于度量 $g_t$ 正定且差是实函数，等价于 $d(\psi-\varphi)=0$。紧流形连通，意味着差为常数。反过来差为常数时路径退化为上一题所述的时间仿射情形，故为光滑测地线。

</div>

<div data-mb-solution="ch106-ex03-answer" data-mb-for="ch106-ex03">

**106.3** 写 $g=g_{t,z\bar z}>0$，则乘积矩阵为
$$
                     \begin{pmatrix}
                          g & (\partial_z\dot\varphi_t)/2\\
                          (\partial_{\bar z}\dot\varphi_t)/2
                                      & \ddot\varphi_t/4
                         \end{pmatrix}.
$$
其行列式为 $g\ddot\varphi_t/4-|\partial_z\dot\varphi_t|^2/4$，提取 $g/4$ 后为 $(g/4)(\ddot\varphi_t-|\partial\dot\varphi_t|_g^2)$。由于 $\partial_s=\frac12(\partial_t-i\partial_\theta)$，$\partial_{\bar s}=\frac12(\partial_t+i\partial_\theta)$，且势与 $\theta$ 无关，每个时间一阶导有因子 $1/2$，两次时间导的因子为 $1/4$，与计算相符。

</div>

<div data-mb-solution="ch106-ex04-answer" data-mb-for="ch106-ex04">

**106.4** $\widetilde\omega\ge0$ 与左上块严格正一起，按 (106.6) 的 Schur 补判据给 $\ddot\varphi_t-|\partial\dot\varphi_t|_{g_t}^2\ge0$。故由 (106.8)，能量的二阶导非负，沿这条路径为凸函数。第一百零五章的凹性针对直线路径；直线上 $\ddot\varphi_t=0$，其 Schur 补为 $-|\partial(\psi-\varphi)|_{g_t}^2$，一般严格为负，因此它并不满足本题假设。两种路径类别不同，不存在矛盾。

</div>

<div data-mb-solution="ch106-ex05-answer" data-mb-for="ch106-ex05">

**106.5** 对固定 $x$，(106.5) 给 $\ddot\varphi_t(x)=|\partial\dot\varphi_t|_{g_t}^2(x)\ge0$，所以时间函数凸，在区间 $[0,1]$ 中不超过端点连线，即 $\varphi_t(x)\le(1-t)\varphi_0(x)+t\varphi_1(x)$。而由 (106.8)，测地线上 $E(\varphi_t)$ 的二阶导为零，所以 $E(\varphi_t)=(1-t)E(\varphi_0)+tE(\varphi_1)$；后者是对整个势及其随时间改变的体积形式定义的能量，并不是简单的逐点势平均。

</div>

[返回第一百零六章习题](106_kahler_potential_geodesics_and_homogeneous_monge_ampere.md#习题)

## 第一百零七章

<div data-mb-solution="ch107-ex01-answer" data-mb-for="ch107-ex01">

**107.1** 在复 $n$ 维中，度量对自身的复迹为 $n$；或直接代入 (107.1)，得 $S_\varphi\omega_\varphi^n=n\lambda\omega_\varphi^n$，其中 $\omega_\varphi^n$ 处处正，故 $S_\varphi=n\lambda$。又由 (107.2)，固定类的平均标量曲率为 $\bar S$，所以 $\bar S=n\lambda$，即 $\lambda=\bar S/n$。

</div>

<div data-mb-solution="ch107-ex02-answer" data-mb-for="ch107-ex02">

**107.2** 设 $\theta(x)=x\log x-x+1$。有 $\theta'(x)=\log x$、$\theta''(x)=1/x>0$，故严格凸函数 $\theta$ 在 $x=1$ 取唯一最小值 $0$。积分并利用 $\int_X f_\varphi\omega^n/V=1$ 得
$$
 H(\varphi)=\frac1V\int_X
              \big(f_\varphi\log f_\varphi-f_\varphi+1\big)\omega^n\ge0.
$$
若积分等于零，连续非负被积函数须处处为零，否则在某个开集正而产生严格正积分。所以 $f_\varphi=1$ 处处，即 $\omega_\varphi^n=\omega^n$；反过来当它等于 $1$，对数为零，熵也等于零。

</div>

<div data-mb-solution="ch107-ex03-answer" data-mb-for="ch107-ex03">

**107.3** 由 (107.5)，
$$
             E_\omega(\varphi)=\frac1V\sum_{j=0}^{n-1}
                        \int_X\varphi\,\omega_\varphi^j\wedge\omega^{n-j}.
$$
而 $(n+1)E(\varphi)$ 是同一个和再加 $j=n$ 的一项，因此
$$
                   (n+1)E(\varphi)-E_\omega(\varphi)
                              =\frac1V\int_X\varphi\,\omega_\varphi^n.
$$
左侧沿路径的导数由 (105.2) 和 (107.6) 为 $(n+1)V^{-1}\int\dot\varphi_t\omega_t^n-nV^{-1}\int\dot\varphi_t\omega\wedge\omega_t^{n-1}$。右侧直接求导得 $V^{-1}\int\dot\varphi_t\omega_t^n+(n/V)\int\varphi_t\mathcal D\dot\varphi_t\wedge\omega_t^{n-1}$。对第二项作空间分部积分，将 $\mathcal D$ 移到 $\varphi_t$，代入 $\mathcal D\varphi_t=\omega_t-\omega$，便得到与左侧完全相同的导数。

</div>

<div data-mb-solution="ch107-ex04-answer" data-mb-for="ch107-ex04">

**107.4** 当 $n=1$ 时，(107.5) 中只有 $j=0$ 一项，故 $E_{\rho_\omega}(\varphi)=V^{-1}\int_X\varphi\,\rho_\omega$，且 $\bar S=V^{-1}\int_X\rho_\omega$。加入常数 $c$ 后，该项增加 $c\bar S$；而 $E(\varphi+c)=E(\varphi)+c$，故 $\bar S E$ 增加同一数值。$H$ 只依赖 $\omega_\varphi$，加入常数不变，所以 (107.8) 整体不变。

</div>

<div data-mb-solution="ch107-ex05-answer" data-mb-for="ch107-ex05">

**107.5** 若 $\rho_\omega=0$，则 $\bar S=0$，对于任何常数 $\varphi$ 都有 $\omega_\varphi=\omega$，相应 $S_\varphi=0$。由 (107.9)，所有方向上的变分为零，故这些势是临界点。另一方面 $\mathcal M=H$，由熵非负且常数势满足 $f_\varphi=1$，它们取全局最小值 $0$。若其他势也取 $0$，熵等号迫使 $\omega_\varphi^n=\omega^n$，进而由定理 104.1，$\varphi$ 必为常数。一般参考度量非 Ricci 平坦时，$\mathcal M$ 另含两种能量项，不能仅以熵非负证明零势极小；若参考度量甚至不具有常标量曲率，(107.9) 在零势处就不对所有方向消失，因而连局部极小点也不是。

</div>

[返回第一百零七章习题](107_mabuchi_k_energy_and_constant_scalar_curvature.md#习题)

## 第一百零八章

<div data-mb-solution="ch108-ex01-answer" data-mb-for="ch108-ex01">

**108.1** 在 $n=1$ 时有 $\delta_h g=h_{z\bar z}$，故 $\delta_h R=-\partial_z\partial_{\bar z}(h_{z\bar z}/g)=-\partial_z\partial_{\bar z}\Delta_\varphi h$。对商求导得到
$$
 \delta_h S=\frac{\delta_h R}{g}-\frac{R\,\delta_h g}{g^2}
            =-\Delta_\varphi^2 h-\frac{R h_{z\bar z}}{g^2}.
$$
后一项正是一维的度量双收缩 $\langle R,H_h\rangle_G$，表现了逆度量的微分；第一项是 Ricci 变化取迹，吻合 (108.4)。

</div>

<div data-mb-solution="ch108-ex02-answer" data-mb-for="ch108-ex02">

**108.2** 由复 Laplace 定义，$\int_X\Delta_\varphi h\,\omega_\varphi^n=n\int_X\mathcal D h\wedge\omega_\varphi^{n-1}$。后式是闭形式与精确形式的积分，Stokes 给零。另一方面 (108.2) 的体积微分说 $\delta_h\int\omega_\varphi^n=\int\Delta_\varphi h\,\omega_\varphi^n=0$，这与 (104.1) 的总体积恒为 $V$ 完全一致。

</div>

<div data-mb-solution="ch108-ex03-answer" data-mb-for="ch108-ex03">

**108.3** Ricci 平坦时 $\lambda=0$，所以 (108.6) 给 $L_\varphi=-\Delta_\varphi^2$。按自伴性，
$$
           \int_X hL_\varphi h\,\omega_\varphi^n
                     =-\int_X(\Delta_\varphi h)^2\,\omega_\varphi^n\le0.
$$
等号意味着 $\Delta_\varphi h=0$ 处处，再利用 $\int h\Delta_\varphi h=-\int|\partial h|^2$（积分均用 $\omega_\varphi^n$），得 $dh=0$。由连通性，$h$ 是常数。常数势的 Laplace 导数为零，确实取等。

</div>

<div data-mb-solution="ch108-ex04-answer" data-mb-for="ch108-ex04">

**108.4** $g=(1+t)^{-2}$，所以 $\log g=-2\log(1+t)$，其 Ricci 系数 $-\partial_z\partial_{\bar z}\log g=2/(1+t)^2=2g$，故 $\lambda=2$。令 $h=f(t)=(t-1)/(t+1)$，则 $f'=2/(1+t)^2$、$f''=-4/(1+t)^3$，混合导为 $f'+tf''=2(1-t)/(1+t)^3$。除以 $g$ 得 $\Delta h=2(1-t)/(1+t)=-2h$。在另一坐标 $\zeta=1/z$ 中 $h=(1-|\zeta|^2)/(1+|\zeta|^2)$，故它延拓为整个 $\mathbb P^1$ 上的光滑实函数。由 (108.6)，$Lh=-\Delta^2 h-2\Delta h=-4h+4h=0$。该函数在 $z=0$ 为 $-1$、在无穷远为 $1$，故非常数。

</div>

<div data-mb-solution="ch108-ex05-answer" data-mb-for="ch108-ex05">

**108.5** 若 $\Delta_\varphi h=-\mu h$，再作用 Laplace 得 $\Delta_\varphi^2 h=\mu^2h$。代入 (108.6)，$L_\varphi h=-\mu^2h+\lambda\mu h=\mu(\lambda-\mu)h$。因为 $\mu>0$，要使非零特征函数落入线性化核，必须 $\mu=\lambda$。当 $\lambda>0$ 时，如果复 Laplace 的负谱中存在特征值 $-\lambda$，其特征函数即给非平凡核；若没有相应特征值，则该种机制不产生核。

</div>

[返回第一百零八章习题](108_kahler_scalar_curvature_linearization.md#习题)

## 第一百零九章

<div data-mb-solution="ch109-ex01-answer" data-mb-for="ch109-ex01">

**109.1** 由于参考度量满足 Einstein 等式，可取 $F=0$ 满足 (109.1)。零势使 $\omega_{\varphi_t}=\omega$，对数体积比为零，$\lambda\varphi_t-F=0$，时间导数也为零，故满足 (109.3)。任意另一个同初值的光滑严格正解，用定理 109.1 双向比较，均不超过对方，故必等于零势。这个结论只在所比较解的共同光滑存在区间内使用，不需要事先证明一般解存在。

</div>

<div data-mb-solution="ch109-ex02-answer" data-mb-for="ch109-ex02">

**109.2** 加上的量只依赖时间，$\mathcal D(Ce^{\lambda t})=0$，所以 $\omega_{\varphi_t}=\omega_{\psi_t}$。直接求导，
$$
 \partial_t\varphi_t=\partial_t\psi_t+\lambda Ce^{\lambda t}
           =\log\frac{\omega_{\psi_t}^n}{\omega^n}
                    +\lambda\psi_t-F+\lambda Ce^{\lambda t}
           =\log\frac{\omega_{\varphi_t}^n}{\omega^n}
                                      +\lambda\varphi_t-F.
$$
因此规范方程允许这种不同初始常数所对应的平移，且每个时刻的度量完全相同。

</div>

<div data-mb-solution="ch109-ex03-answer" data-mb-for="ch109-ex03">

**109.3** 由初值差的绝对值至多 $d$，将 $\varphi$ 与 $\psi$ 分别放到 (109.4) 两个角色，得到 $\sup_X(\varphi_t-\psi_t)\le e^{\lambda t}d$ 和 $\sup_X(\psi_t-\varphi_t)\le e^{\lambda t}d$。两者合并为 $\|\varphi_t-\psi_t\|_\infty\le de^{\lambda t}$。$\lambda<0$ 时上界指数衰减（只在共同存在区间）；$\lambda=0$ 时保持初始界；$\lambda>0$ 时允许指数增长，但不是实际差值一定增长的断言。

</div>

<div data-mb-solution="ch109-ex04-answer" data-mb-for="ch109-ex04">

**109.4** 在 $\lambda=0$ 且 $\varphi_0=0$ 时，由 (109.3) 得 $u_0=\dot\varphi_0=-F$。所以 (109.6) 给 $-\sup_XF\le\dot\varphi_t(x)\le-\inf_X F$。固定 $x$ 对时间积分至 $t$，并用 $\varphi_0(x)=0$，立即得到 $-t\sup_XF\le\varphi_t(x)\le-t\inf_XF$。

</div>

<div data-mb-solution="ch109-ex05-answer" data-mb-for="ch109-ex05">

**109.5** 由 (109.7) 的体积导数，有
$$
 \frac d{dt}\int_X\omega_t^n
     =\int_X(-S_{\varphi_t}+n\lambda)\omega_t^n.
$$
(109.1) 给 $\rho_\omega$ 与 $\lambda\omega$ 同类，故第107章的平均曲率为 $\bar S=(n/V)\int_X\rho_\omega\wedge\omega^{n-1}=n\lambda$。流保持固定类，故由 (107.2)，$\int_X S_{\varphi_t}\omega_t^n=V\bar S=n\lambda V$，而总质量为 $V$。代入右端得到 $-n\lambda V+n\lambda V=0$，与 (104.1) 的总质量结论一致。

</div>

[返回第一百零九章习题](109_kahler_ricci_flow_potential_and_comparison.md#习题)

## 第一百一十章

<div data-mb-solution="ch110-ex01-answer" data-mb-for="ch110-ex01">

**110.1** 一维实 Hessian $\phi''(x)=1>0$，矩坐标 $y=\phi'(x)=x$，故梯度像为整个实轴。由 (110.2)，$\omega_\Phi=(2\pi)^{-1}dx\wedge d\theta=(2\pi)^{-1}dy\wedge d\theta$；由 (110.1)，复 Hessian 的单一系数为 $1/|z|^2$。因为 $x=\log|z|^2$ 的范围是整个 $\mathbb R$（$\mathbb C^*$ 的模长可以为任意正数），而角度周期只影响 $\theta$，所以不限制矩坐标 $y$。

</div>

<div data-mb-solution="ch110-ex02-answer" data-mb-for="ch110-ex02">

**110.2** 有 $y_j=a_j e^{a_jx_j}$，因 $a_j>0$，每一个 $y_j$ 可独立取得任意正数，逆为 $x_j=a_j^{-1}\log(y_j/a_j)$，所以梯度像是 $(0,\infty)^n$。实 Hessian 是对角矩阵 $\operatorname{diag}(a_j^2e^{a_jx_j})$，严格正定。相应复 Hessian 由 (110.1) 为具有正对角元 $a_j^2 e^{a_jx_j}/|z_j|^2$ 的对角矩阵，故在 $(\mathbb C^*)^n$ 中严格 psh。

</div>

<div data-mb-solution="ch110-ex03-answer" data-mb-for="ch110-ex03">

**110.3** 令 $D=\operatorname{diag}(y_1,\ldots,y_n)$，则 $H=D-yy^T$。由行列式引理，
$$
 \det H=\det D\,(1-y^TD^{-1}y)
       =\left(\prod_{j=1}^n y_j\right)
                  (1-\sum_{j=1}^n y_j)
       =\prod_{j=0}^n y_j .
$$
在开单纯形上每个 $y_j>0$，故 $\det H>0$，这与梯度 Jacobian 为正以及其局部微分同胚性相符。注意 Hessian 的正定性已由方差公式证明，而行列式正性本身在高维不一定能单独推出矩阵正定。

</div>

<div data-mb-solution="ch110-ex04-answer" data-mb-for="ch110-ex04">

**110.4** 将势乘以 $a$ 得 $\phi_a=a\phi$，故 $y^{(a)}=\nabla\phi_a=a\nabla\phi=ay$，矩像是 $\{y_j^{(a)}>0,\ \sum_j y_j^{(a)}<a\}$，即开单纯形缩放为 $a$ 倍。其体积为原体积的 $a^n$ 倍，所以由 (110.5) 得全部环面轨道的质量 $n!(a^n/n!)=a^n$。稠密轨道补集为零测，故整个射影空间体积同为 $a^n$；也可直接由 $\omega_{\phi_a}=a\omega_{\rm FS}$ 取顶次外积验证。

</div>

<div data-mb-solution="ch110-ex05-answer" data-mb-for="ch110-ex05">

**110.5** 加入仿射函数只改变一阶导数，实 Hessian 保持不变，故由 (110.1)–(110.2)，环面轨道上的 Kähler 形式不变。矩坐标变成 $\tilde y=y+b$，矩像成为 $Y+b$。而 $b\cdot x+c=\sum_jb_j\log|z_j|^2+c$ 在 $(\mathbb C^*)^n$ 上是 pluriharmonic，却可能在紧化的坐标超平面处趋于无穷大或负无穷。比如 $\mathbb P^1$ 的环面中取 $b=1$，则 $\log|z|^2$ 在 $z=0$ 趋于负无穷。因此局部 Kähler 形式不变不代表相同的势差在紧化后能成为全局光滑函数。

</div>

[返回第一百一十章习题](110_toric_kahler_potentials_and_moment_coordinates.md#习题)

## 第一百一十一章

<div data-mb-solution="ch111-ex01-answer" data-mb-for="ch111-ex01">

**111.1** 对 $\phi=\frac12x^TAx$，$y=Ax$，因 $A$ 正定，梯度逆为 $x=A^{-1}y$。代入 $U(y)=x\cdot y-\phi(x)$，得到
$$
                         U(y)=\tfrac12 y^TA^{-1}y .
$$
于是 $\nabla U=A^{-1}y=x$，且 Hessian $D_y^2U=A^{-1}=(D_x^2\phi)^{-1}$，正好核对 (111.2)。

</div>

<div data-mb-solution="ch111-ex02-answer" data-mb-for="ch111-ex02">

**111.2** 固定 $t$ 时 $y=a(t)x$，逆为 $x=y/a(t)$。所以 $U_t(y)=y^2/(2a(t))$，定义在固定的整个实轴上。按 (111.5)，测地线条件恰是 $\partial_{tt}U_t(y)=0$ 对所有 $y$ 成立，等价于 $(1/a(t))''=0$，即 $1/a(t)$ 为时间仿射函数，并在所取区间严格正。直接检验也可：$\ddot\phi_t=a''(t)x^2/2$，$(\partial_x\dot\phi_t)^2/\partial_{xx}\phi_t=(a'(t))^2x^2/a(t)$，二者相等恰给 $a a''-2(a')^2=0$，即同一条件。

</div>

<div data-mb-solution="ch111-ex03-answer" data-mb-for="ch111-ex03">

**111.3** 写 $d=b-a$、$y=e^{x+a_t}/(1+e^{x+a_t})$。则 $\partial_x y=y(1-y)$，$\partial_t y=d y(1-y)$，而 $\dot\phi_{a_t}=dy$，所以
$$
      \ddot\phi_{a_t}=d^2y(1-y),\qquad
      \partial_x\dot\phi_{a_t}=d y(1-y),\qquad
      \partial_{xx}\phi_{a_t}=y(1-y)>0.
$$
由此 $(\partial_x\dot\phi_{a_t})^2/\partial_{xx}\phi_{a_t}=d^2y(1-y)=\ddot\phi_{a_t}$，确实满足测地线方程。

</div>

<div data-mb-solution="ch111-ex04-answer" data-mb-for="ch111-ex04">

**111.4** 这里 $n=2$，$d=(1,-1)$。由 (111.8)，两端能量分别为 $0$ 与 $(1-1)/3=0$，差为零。由 (111.9)，速度平方为 $[(1-1)^2+(1^2+(-1)^2)]/(3\cdot4)=1/6$，严格正。因 $(111.7)$ 的末势在 $[0:1:0]$ 与 $[0:0:1]$ 处值分别为 $1$ 与 $-1$，它不是常数势，所以由紧流形上实 pluriharmonic 函数常值的结论，其 Kähler 形式不可能与零势完全一致。零能量差只是某个标量泛函保持相同，并不意味着整份度量或路径速度相同。

</div>

<div data-mb-solution="ch111-ex05-answer" data-mb-for="ch111-ex05">

**111.5** 单纯形统一概率分布中，固定 $y_1=s$，剩余 $n-1$ 个自由坐标满足总和小于 $1-s$，截面体积为 $(1-s)^{n-1}/(n-1)!$，乘概率密度 $n!$ 后得边缘密度 $n(1-s)^{n-1}$。故
$$
 \mathbb E(y_1^2)=n\int_0^1 s^2(1-s)^{n-1}\,ds
                 =\frac{2}{(n+1)(n+2)},
$$
其中积分可对 $s^2$ 两次分部计算。置换 $y_0,\ldots,y_n$ 诱导开单纯形的仿射双射，保持其统一概率分布（仿射双射的实 Jacobian 模为常数，且映整个单纯形到自身，故该常数为 $1$）。所以该二阶矩对所有坐标包括 $y_0$ 相同。设不同坐标的交叉矩都为 $C$，对 $\sum_{i=0}^n y_i=1$ 平方取期望得 $1=(n+1)\cdot2/((n+1)(n+2))+(n+1)nC$。解得 $C=1/((n+1)(n+2))$。

</div>

[返回第一百一十一章习题](111_legendre_geodesics_and_projective_examples.md#习题)

## 第一百一十二章

<div data-mb-solution="ch112-ex01-answer" data-mb-for="ch112-ex01">

**112.1** $H=\operatorname{diag}(a_1,\ldots,a_n)$ 是常正定矩阵，梯度坐标为 $y_j=a_j x_j$，对偶 Hessian 为 $K=\operatorname{diag}(1/a_j)$。因 $K^{ij}$ 都是常数，(112.3) 的二重导数全为零，所以标量曲率 $S=0$。在 (112.1) 中 $\log\det H=\log(\prod_j a_j)$ 为常数，混合二阶导全零，亦得到 $S=0$。

</div>

<div data-mb-solution="ch112-ex02-answer" data-mb-for="ch112-ex02">

**112.2** 由于势为两组独立变量之和，实 Hessian 为分块对角矩阵 $\operatorname{diag}(H_1,H_2)$，梯度坐标分成 $(y,y')=(\nabla\phi_1,\nabla\phi_2)$。各逆对偶 Hessian 分块就是相应的 $H_1,H_2$，分别只依赖自己的变量，所有跨块元素为零。于是 (112.3) 的求和可以拆成块内双重导数之和，正是 $S_1(y)+S_2(y')$。

</div>

<div data-mb-solution="ch112-ex03-answer" data-mb-for="ch112-ex03">

**112.3** 对固定的 $j$，$i=j$ 项 $\partial_{y_j}(y_j-y_j^2)=1-2y_j$，每个 $i\ne j$ 项 $\partial_{y_i}(-y_i y_j)=-y_j$，所以
$$
                        \sum_i\partial_{y_i}H_{ij}
                                 =1-(n+1)y_j.
$$
再对 $y_j$ 求导并求和，得到 $-n(n+1)$。由 (112.3) 还需取负号，故 $S=n(n+1)$。

</div>

<div data-mb-solution="ch112-ex04-answer" data-mb-for="ch112-ex04">

**112.4** $\phi'=e^x=y>0$、$\phi''=e^x=y$，因此 $\xi(y)=y$，其二阶导为零，(112.4) 给 $S=0$。在原复坐标中 $e^x=|z|^2$，故 $\omega_\Phi=\mathcal D|z|^2=(i/2\pi)dz\wedge d\bar z$，是平坦标准形式，Ricci 系数为常度量的对数二阶导即零，也得 $S=0$。

</div>

<div data-mb-solution="ch112-ex05-answer" data-mb-for="ch112-ex05">

**112.5** 因 $\xi>0$，由 $dy/dx=\xi(y)$ 可写
$$
                   x(y)=x_0+\int_{y_0}^y\frac{ds}{\xi(s)} .
$$
此函数严格增加，故在其像上可取逆 $y(x)$，然后由 $\phi_x=y(x)$ 积分，
$\phi(x)=\phi(x_0)+\int_{x_0}^x y(s)\,ds$。等价地 $\phi(x(y))=\phi(x_0)+\int_{y_0}^y s/\xi(s)\,ds$。若 $S\equiv s$，Abreu 一维公式是 $\xi''(y)=-s$，两次积分得到 $\xi(y)=-sy^2/2+Ay+B$；要形成所需势，仍必须限制区间使 $\xi>0$，并额外满足任何紧化边界要求。

</div>

[返回第一百一十二章习题](112_abreu_scalar_curvature_formula_in_moment_coordinates.md#习题)

## 第一百一十三章

<div data-mb-solution="ch113-ex01-answer" data-mb-for="ch113-ex01">

**113.1** $\phi'(x)=ae^x/(1+e^x)=y$，$\phi''(x)=ae^x/(1+e^x)^2=y(1-y/a)=y(a-y)/a$。当 $x$ 从负无穷趋向正无穷，$y$ 从 $0$ 增至 $a$。所得 $H(y)=y(a-y)/a$ 在两端均为零，导数 $H'(y)=1-2y/a$ 在 $0,a$ 分别为 $1,-1$。因此它满足 (113.4) 的所有边界条件，正是 (113.8)。

</div>

<div data-mb-solution="ch113-ex02-answer" data-mb-for="ch113-ex02">

**113.2** 若 $H$ 在开区间为仿射函数，则由连续延拓，其在闭区间也是同一个仿射函数。但 $H(0)=H(a)=0$，两端不同，所以线性斜率和常数项均为零，$H\equiv0$，这与内部 $H>0$ 矛盾。亦可见仿射函数的导数处处相同，而 (113.4) 要求端点斜率分别为 $1,-1$，直接不可能。

</div>

<div data-mb-solution="ch113-ex03-answer" data-mb-for="ch113-ex03">

**113.3** 取 $q=y^2$，有 $q(0)=0,q(a)=a^2,q''=2$，所以 (113.6) 给
$$
               \int_0^a S(y)y^2\,dy=a^2-2\int_0^a H(y)\,dy .
$$
令 $H=y-y^2/a$，其积分为 $a^2/2-a^2/3=a^2/6$，右端成为 $a^2-a^2/3=2a^2/3$。直接代入 $S=2/a$ 积分，左端 $(2/a)\,a^3/3=2a^2/3$，吻合。

</div>

<div data-mb-solution="ch113-ex04-answer" data-mb-for="ch113-ex04">

**113.4** 取 $q=1$，由 (113.6)，$\int_0^a S(y)\,dy=2$，故 $Aa+Ba^2/2=2$。取 $q=y$ 同样得 $\int_0^a S(y)y\,dy=a$，故 $Aa^2/2+Ba^3/3=a$。将前式乘 $a/2$ 再从后式减去，得到 $Ba^3(1/3-1/4)=0$。$a>0$，故 $B=0$，代回得 $A=2/a$。因此这种仿射曲率必须恰为常曲率。

</div>

<div data-mb-solution="ch113-ex05-answer" data-mb-for="ch113-ex05">

**113.5** 从 (113.9) 得相对势
$$
        \psi(z)=a\log\frac{1+e^{-d}|z|^2}{1+|z|^2}+C.
$$
当 $z=0$ 时其值为 $C$，当 $|z|\to\infty$ 时对数参数趋于 $e^{-d}$，故延拓值为 $C-ad$；用 $\zeta=1/z$ 写相同分式，也可确认无穷远处光滑。若两个不同参数 $d,d'$ 所得度量相同，则两相对势之差为全局实 pluriharmonic 函数，紧连通性推出差为常数。但这两个势各自在无穷远与零点处的值之差分别为 $-ad$、$-ad'$，加常数不改变两点差。因此必须 $d=d'$，矛盾。故不同参数给不同度量，尽管它们彼此由射影伸缩自同构拉回而来。

</div>

[返回第一百一十三章习题](113_toric_projective_line_boundary_and_constant_curvature.md#习题)

## 第一百一十四章

<div data-mb-solution="ch114-ex01-answer" data-mb-for="ch114-ex01">

**114.1** 对任意 $z\ne0$，选整数 $k$ 使 $1\le q^k\|z\|\le q$（例如将 $\log_q\|z\|$ 平移到 $[0,1]$），则 $q^k z$ 与 $z$ 是同一商点，且落在所给闭壳层内。该壳层有界闭，故紧；它在连续商映射下的像覆盖全部 $X_q$，所以 $X_q$ 紧致。但覆盖空间中同一代表的所有伸缩 $q^kz$ 的模长随 $k\to+\infty$ 无界，原覆盖空间本身不紧，商的紧性来自周期辨认。

</div>

<div data-mb-solution="ch114-ex02-answer" data-mb-for="ch114-ex02">

**114.2** 对 $n=2$，空间微分同胚于 $S^3\times S^1$，按 (114.3) 有 $(b_0,b_1,b_2,b_3,b_4)=(1,1,0,1,1)$。Euler 特征为 $1-1+0-1+1=0$。$b_2=0$ 使所有闭二次形式精确，任何假设的 Kähler 体积积分将由 Stokes 为零而矛盾；另外第一 Betti 数 $1$ 为奇数，也违反紧 Kähler 流形的 Hodge 分解偶性。

</div>

<div data-mb-solution="ch114-ex03-answer" data-mb-for="ch114-ex03">

**114.3** 在点 $(r,0,\ldots,0)$，$t=r^2$，$dt=2r\,dx_1$，而 $\beta=\pi^{-1}\sum_j dx_j\wedge dy_j$。故
$$
             d\omega_H=-t^{-2}dt\wedge\beta
                 =-\frac{2}{\pi r^3}
                          dx_1\wedge\sum_jdx_j\wedge dy_j .
$$
其中 $dx_1\wedge dx_2\wedge dy_2$ 的系数为 $-2/(\pi r^3)$，非零；$n\ge2$ 保证该方向存在。因此 $\omega_H$ 不闭。

</div>

<div data-mb-solution="ch114-ex04-answer" data-mb-for="ch114-ex04">

**114.4** 对 $e^{-f}\omega_H$ 求外微分，得到 $e^{-f}(\vartheta-df)\wedge\omega_H$。若为零，将它再与 $\omega_H^{n-2}$ 外积，得到 $(\vartheta-df)\wedge\omega_H^{n-1}=0$。由于 $\omega_H$ 非退化，任意一形式 $\alpha$ 可写为 $\iota_v\omega_H$，于是 $\alpha\wedge\omega_H^{n-1}=(1/n)\iota_v(\omega_H^n)$；若为零，则体积形式内乘单射迫使 $v=0$，故 $\alpha=0$。应用于 $\vartheta-df$ 得 $\vartheta=df$。但其在伸缩产生的闭回路上的积分是 $-2\log q\ne0$，而全局恰当一形式在闭回路上的积分为零，矛盾。所以不存在这个全局共形因子。

</div>

<div data-mb-solution="ch114-ex05-answer" data-mb-for="ch114-ex05">

**114.5** 当 $n=1$ 时，极坐标商同样给 $S^1\times S^1$，即实二维环面，其 $H^2_{\rm dR}\cong\mathbb R$ 而非零。形式 $\omega_H=t^{-1}\beta$ 仍在伸缩下不变且严格正；实二维中二次形式已是顶次形式，其外微分三次形式必为零，故 $\omega_H$ 已经 Kähler。高维情形中二次形式不是顶次形式，外微分可非零，而且 $H^2=0$ 给全局拓扑障碍，两个条件在维数一都不再相同。

</div>

[返回第一百一十四章习题](114_hopf_manifolds_and_non_kahler_geometry.md#习题)

## 第一百一十五章

<div data-mb-solution="ch115-ex01-answer" data-mb-for="ch115-ex01">

**115.1** 若 $d\omega=0$，Leibniz 法则给 $d(\omega^{n-1})=(n-1)d\omega\wedge\omega^{n-2}=0$，故 Kähler 蕴含平衡。若 $d(\omega^{n-1})=0$，则 $\partial(\omega^{n-1})$ 与 $\bar\partial(\omega^{n-1})$ 的类型分别为 $(n,n-1)$ 与 $(n-1,n)$，类型独立使这两项分别为零，故 $\partial\bar\partial(\omega^{n-1})=0$，得到 Gauduchon 条件。当 $n=2$ 时 $n-1=1$，平衡正是 $d\omega=0$，故与 Kähler 条件相同。

</div>

<div data-mb-solution="ch115-ex02-answer" data-mb-for="ch115-ex02">

**115.2** 由 $\omega$ 闭，$d(\omega^{n-1})=0$。若 $e^h\omega$ 平衡，就有
$$
           0=d(e^{(n-1)h}\omega^{n-1})
                     =(n-1)e^{(n-1)h}dh\wedge\omega^{n-1}.
$$
因 $n>1$，正标量因子可除；非退化形式使 $dh\mapsto dh\wedge\omega^{n-1}$ 单射（115.1 节），所以 $dh=0$。由连通性 $h$ 为常数。反之当 $h$ 常数时全局缩放保持 Kähler 和平衡条件。

</div>

<div data-mb-solution="ch115-ex03-answer" data-mb-for="ch115-ex03">

**115.3** 令 $T=\omega^{n-1}$，Gauduchon 条件为 $\mathcal DT=0$。双重积分分部给 $\int_X\mathcal D f\wedge T=\int_X f\mathcal DT=0$，不需要 $dT=0$。若 $\mathcal Df$ 半正定，$\mathcal Df\wedge T$ 的密度非负；且在某点 $H_f$ 非零时，正半定矩阵相对于正定度量的迹严格正，所以顶次密度在那里严格正。由积分零得 $H_f=0$ 处处。$f$ 因而是全局实 pluriharmonic 函数，在紧致连通复流形上由最大原理必为常数。

</div>

<div data-mb-solution="ch115-ex04-answer" data-mb-for="ch115-ex04">

**115.4** 由定理 115.1，两个代表必相差一个恒定正因子，设 $\tilde\omega=e^h\omega$，$h$ 常数。取外积的 $n$ 次幂并积分得 $\int_X\tilde\omega^n=e^{nh}\int_X\omega^n$。因为两边指定总量相等且严格正，必有 $e^{nh}=1$，故 $h=0$，即两形式完全相同。

</div>

<div data-mb-solution="ch115-ex05-answer" data-mb-for="ch115-ex05">

**115.5** $\omega_H=t^{-1}\beta$ 在伸缩下不变。其 Gauduchon 性由 $\mathcal D(t^{-(n-1)})\wedge\beta^{n-1}=0$ 给出：径向迹因子为 $n f'(t)+tf''(t)$，当 $f=t^{-(n-1)}$ 时正好为零，故 (115.3) 成立。又 $d\omega_H=\vartheta\wedge\omega_H$ 且 $\vartheta=-d\log t$ 是可降到商空间的闭形式，因而它局部共形 Kähler。若它还平衡，由 115.1 节的单射论证（$n\ge2$）必有 $\vartheta=0$，而它在伸缩产生的闭回路上的积分为 $-2\log q\ne0$，矛盾。事实上 115.4 节以全局精确半正形式 $\alpha=\mathcal D\log t$ 的积分障碍证明了 Hopf 流形上任何平衡形式都不可能存在。

</div>

[返回第一百一十五章习题](115_balanced_gauduchon_and_conformal_hermitian_geometry.md#习题)

## 第一百一十六章

<div data-mb-solution="ch116-ex01-answer" data-mb-for="ch116-ex01">

**116.1** Bott–Chern 代表满足 $\bar\partial\alpha=0$。改变代表加 $\partial\bar\partial\eta=-\bar\partial\partial\eta$，是 Dolbeault 边界，故第一个映射良定义。Dolbeault 代表 $\bar\partial\alpha=0$ 当然满足 $\partial\bar\partial\alpha=0$，而其改变代表的 $\bar\partial$ 边界也在 Aeppli 的分母内，所以第二个映射良定义。反过来 Aeppli 代表只有 $\partial\bar\partial\alpha=0$，不保证 $\bar\partial\alpha=0$；例如在复维一的局部圆盘上取 $\alpha=\bar z\,dz$，它因类型超出维数而 $\partial\bar\partial$ 闭，但 $\bar\partial\alpha=d\bar z\wedge dz\ne0$，故不能直接作为 Dolbeault 代表。Aeppli 的分母还包含 $\partial$ 边界，通常也不是 Dolbeault 边界。

</div>

<div data-mb-solution="ch116-ex02-answer" data-mb-for="ch116-ex02">

**116.2** 当 $(p,q)=(0,0)$ 时，所有负指标空间为零，故分母均为零。Bott–Chern 的函数代表满足 $\partial f=\bar\partial f=0$，即 $df=0$，连通性给复常数。Aeppli 的函数代表满足 $\partial\bar\partial f=0$，所以它的实部和虚部都是实 pluriharmonic 函数（复共轭交换两种导数且只改变零式的符号）。紧流形上实 pluriharmonic 函数由最大原理必为常数，故 $H_A^{0,0}\cong\mathbb C$，与 $H_{BC}^{0,0}$ 一致。

</div>

<div data-mb-solution="ch116-ex03-answer" data-mb-for="ch116-ex03">

**116.3** Gauduchon 条件使 $\omega^{n-1}$ 为 Aeppli 代表。设 $T$ 是给定光滑非零闭半正定 $(1,1)$ 形式，则它同时 $\partial,\bar\partial$ 闭，给出 Bott–Chern 代表。$T\wedge\omega^{n-1}$ 是非负顶次形式，并且在 $T\ne0$ 的某点严格正（可在 $\omega$ 的酉基中计算为 $T$ 的迹乘正常数）。由连续性，在某个开集上仍严格正，故 $\int_X T\wedge\omega^{n-1}>0$。若 $[\omega^{n-1}]_A=0$，配对 (116.4) 的良定义性会迫使积分为零，矛盾。故该 Aeppli 类非零。

</div>

<div data-mb-solution="ch116-ex04-answer" data-mb-for="ch116-ex04">

**116.4** 在穿孔复空间上，以 $\beta$ 为参考，$\alpha$ 的特征值是一个径向零及 $n-1$ 个切向 $1/t$，而 $\omega_H=t^{-1}\beta$ 的所有特征值均为 $1/t$。所以相对于 $\omega_H$，$\alpha$ 的特征值为一个零和 $n-1$ 个一，其迹为 $n-1$。由顶次外积迹公式，
$$
                         \alpha\wedge\omega_H^{n-1}
                               =\frac{n-1}{n}\omega_H^n.
$$
它在商空间上一致成立。因 $n\ge2$，系数严格正，$\omega_H^n$ 为正体积，所以配对积分严格正，重新证明两类均非零。

</div>

<div data-mb-solution="ch116-ex05-answer" data-mb-for="ch116-ex05">

**116.5** 假设有全局光滑实函数 $f$ 使 $\alpha=\mathcal Df$。由于 $\omega_H$ 是 Gauduchon 形式，(115.1) 直接给 $\int_X\alpha\wedge\omega_H^{n-1}=\int_X\mathcal Df\wedge\omega_H^{n-1}=0$。但是上一题已证明该积分严格正，矛盾。普通 de Rham 精确性则确实成立，因为 $(4\pi)^{-1}d^c\log t$ 是伸缩不变的一形式，可下降到商空间而其外微分正是 $\alpha$。所以它在一般意义下恰当、却不允许用一个全局实势表示该二阶导数。

</div>

[返回第一百一十六章习题](116_bott_chern_aeppli_and_ddbar_obstructions.md#习题)

## 第一百一十七章

<div data-mb-solution="ch117-ex01-answer" data-mb-for="ch117-ex01">

**117.1** 在底空间的任意共同提升中，$L_c,L_d$ 的线性纤维在伸缩后分别乘 $c,d$，故张量积的相容变换乘 $cd$，得到自然同构 $L_c\otimes L_d\simeq L_{cd}$。对偶纤维的相容变换是原纤维变换的逆，故 $L_c^\vee\simeq L_{c^{-1}}$。若 $L_c\simeq L_d$ 全纯同构，则 $L_c\otimes L_d^\vee\simeq L_{c/d}$ 全纯平凡；117.1 节已证明这恰要求 $c/d=1$，故 $c=d$。若相等，显然同一个线丛即同构。

</div>

<div data-mb-solution="ch117-ex02-answer" data-mb-for="ch117-ex02">

**117.2** 当 $n=2,c=q^2$，(117.4) 给 $\binom{2+2-1}{2}=\binom32=3$，可以取覆盖空间上的齐次多项式 $z_1^2,z_1z_2,z_2^2$ 下降成截面作为一组基。$c=q^{-1}$ 不等于任何非负次数的 $q^m$，故空间为零。$c=1=q^0$ 时只有常数截面，维数为 $1$，由 $1$ 张成。

</div>

<div data-mb-solution="ch117-ex03-answer" data-mb-for="ch117-ex03">

**117.3** 记 $p=\log|c|/\log q$，则在伸缩下
$$
 (q^2t)^{-p}|cv|^2=t^{-p}|v|^2q^{-2p}|c|^2=t^{-p}|v|^2,
$$
因 $q^{2p}=|c|^2$，所以范数良定义并严格正。局部框架中的度量系数 $t^{-p}$ 使陈形式成为 $-\mathcal D\log(t^{-p})=p\mathcal D\log t=p\alpha$。$\alpha=(4\pi)^{-1}d(d^c\log t)$，且括号内的一形式在伸缩下不变、能下降到商空间；故这是全局 de Rham 精确形式，任意实倍 $p\alpha$ 也是精确。

</div>

<div data-mb-solution="ch117-ex04-answer" data-mb-for="ch117-ex04">

**117.4** 给线丛 $L,M$ 选 Hermitian 度量 $h_L,h_M$，张量度量的局部系数为 $h_L h_M$，故其陈形式为 $-\mathcal D\log(h_L h_M)=c_1(L,h_L)+c_1(M,h_M)$；对偶度量系数为 $h_L^{-1}$，因而陈形式取负。乘固定的 $\omega^{n-1}$ 并积分，依 Gauduchon 条件，度数不依赖具体选用的 Hermitian 度量，所以得到 $\deg_\omega(L\otimes M)=\deg_\omega(L)+\deg_\omega(M)$ 与 $\deg_\omega(L^\vee)=-\deg_\omega(L)$。对 Hopf 线丛，(117.8) 的 $2(n-1)\log|cd|=2(n-1)(\log|c|+\log|d|)$，而 $\log|c^{-1}|=-\log|c|$，与上述两式一致。

</div>

<div data-mb-solution="ch117-ex05-answer" data-mb-for="ch117-ex05">

**117.5** 选 $\ell\in\mathbb C$ 使 $e^\ell=c$，则覆盖上的光滑无零点函数 $z\mapsto e^{\ell\log\|z\|/\log q}$ 满足 (117.2)，给光滑平凡化。因 $|c|=1$，有 $p=0$，度量 (117.5) 为 $\|v\|^2=|v|^2$，在局部全纯框架中的系数常数，陈曲率为零，从而 (117.7) 给度数为零。但 $c\ne1$ 且 $|c|=1$，不可能等于任何 $q^m$（$q>1,m\ge0$），故 (117.4) 说明没有非零全纯截面，特别无法全纯平凡。光滑截面并不一定全纯，平坦陈连接也可以携带非平凡的回路相容关系；零曲率和零度数均不排除这种全纯线丛的非平凡性，因此这些性质完全相容。

</div>

[返回第一百一十七章习题](117_hopf_holomorphic_line_bundles_and_gauduchon_degree.md#习题)

## 第一百一十八章

<div data-mb-solution="ch118-ex01-answer" data-mb-for="ch118-ex01">

**118.1** 由 (118.5)，当 $n=1$ 时该系数为 $\lambda(p+q-1)$，因为每个指标集合只可能为空集或含一个坐标。故 $(0,0)$ 上为 $-\lambda$，$(1,0)$ 和 $(0,1)$ 上均为 $0$，$(1,1)$ 上为 $+\lambda$。这与直接计算 $[L,\Lambda]$ 在零次形式、单次形式和顶次形式上的作用一致；即使 $\lambda>0$，也不是所有类型的曲率交换子都严格正。

</div>

<div data-mb-solution="ch118-ex02-answer" data-mb-for="ch118-ex02">

**118.2** 此时所有 $\lambda_j=\lambda$，所以 (118.5) 的系数为 $(p+q-n)\lambda$。若调和代表 $u$ 为 $(p,q)$ 型且 $p+q>n$，(118.4) 左侧为零，右侧两个平方范数非负，再加 $(p+q-n)\lambda\|u\|^2$。因该系数严格正，只能有 $u=0$。因此在这个更强的各方向曲率相等假设下，相应类型的 Dolbeault 调和空间为零。

</div>

<div data-mb-solution="ch118-ex03-answer" data-mb-for="ch118-ex03">

**118.3** 新度量系数 $\tilde h=h e^f$，故新第一陈形式
$$
                    c_1(L,\tilde h)=-\mathcal D\log\tilde h
                            =c_1(L,h)-\mathcal D f .
$$
所以曲率变化是一个混合二阶导的精确形式。紧流形上，原正曲率相对于参考度量的最小特征值有统一正下界 $\delta>0$。若 $\|f\|_{C^2}$ 足够小，使 $\mathcal D f$ 的 Hermitian 算子范数小于 $\delta/2$，则对于任何非零向量 $v$，新曲率的值至少为 $\delta\|v\|^2-\frac{\delta}{2}\|v\|^2>0$。故严格正保持。

</div>

<div data-mb-solution="ch118-ex04-answer" data-mb-for="ch118-ex04">

**118.4** 对 $k\ge -n$，令 $d=k+n+1\ge1$。此时
$$
                      \mathcal O(k)
                          =K_{\mathbb P^n}\otimes\mathcal O(d).
$$
$\mathcal O(1)$ 在 Fubini–Study 度量下正，其正整数张量幂 $\mathcal O(d)$ 的第一陈形式是 $d$ 倍正形式，因而是严格正线丛。应用定理 118.1，即得对 $q>0$，$H^q(\mathbb P^n,\mathcal O(k))=0$。

</div>

<div data-mb-solution="ch118-ex05-answer" data-mb-for="ch118-ex05">

**118.5** 半正定只意味着 $\lambda_j\ge0$，可能有某个反全纯方向的集合 $J$ 满足 $\sum_{j\in J}\lambda_j=0$。所以 (118.5) 在 $(n,q)$ 类型中并不能保证统一的正系数 $q\mu$（此时 $\mu$ 可能为零），(118.4) 无法迫使调和形式的范数为零。具体地，在复环面 $\mathbb C^n/\Gamma$ 的标准平坦 Kähler 度量上，平凡线丛有常数纤维度量，曲率为零。对 $1\le q\le n$，非零常系数形式 $dz_1\wedge\cdots\wedge dz_n\wedge d\bar z_1\wedge\cdots\wedge d\bar z_q$ 可下降到复环面，且由于系数常数及平坦度量，$\bar\partial$ 与其伴随均将它送为零。Hodge 定理说明这个非零调和代表给出非零 $(n,q)$ Dolbeault 类，故严格正性不可任意删去。

</div>

[返回第一百一十八章习题](118_twisted_kahler_identities_and_kodaira_vanishing.md#习题)

## 第一百一十九章

<div data-mb-solution="ch119-ex01-answer" data-mb-for="ch119-ex01">

**119.1** 当 $E=\mathcal O$、$q=0$ 时，(119.4) 为 $H^0(X,\mathcal O)^*\simeq H^n(X,K_X)$。由于紧连通复流形上的全纯函数由最大模原理皆为常数，$H^0(X,\mathcal O)\cong\mathbb C$，故对偶维数为 $1$，相应的顶次上同调也为一维。

</div>

<div data-mb-solution="ch119-ex02-answer" data-mb-for="ch119-ex02">

**119.2** 在 $n=1$ 时，(119.6) 为 $H^1(\mathbb P^1,\mathcal O(k))^*\simeq H^0(\mathbb P^1,\mathcal O(-k-2))$。若 $-k-2\ge0$，右侧空间为 $-k-2$ 次齐次二元多项式空间，维数 $-k-1$；否则为零。故
$$
              h^1(\mathbb P^1,\mathcal O(k))=\max(0,-k-1).
$$
对 $k=-1,-2,-3$，结果依次为 $0,1,2$。

</div>

<div data-mb-solution="ch119-ex03-answer" data-mb-for="ch119-ex03">

**119.3** 所有三个线丛均有 $h^1=0$（119.4 节的中间次数消失）。对于 $k<0$，全纯截面为零，且 $h^2(\mathcal O(k))=h^0(\mathcal O(-k-3))$。所以 $k=-3$ 时三元次数零多项式维数为 $1$，得到 $(0,0,1)$。$k=-4$ 时对应一次齐次多项式，维数为 $3$，故 $(0,0,3)$。$k=0$ 时常数截面维数为 $1$，顶次上同调对偶于 $H^0(\mathcal O(-3))=0$，故 $(1,0,0)$。

</div>

<div data-mb-solution="ch119-ex04-answer" data-mb-for="ch119-ex04">

**119.4** 对偶配对按定义作用于闭形式的类，只要 $*_E\alpha$ 是 $\bar\partial_{E^*}$ 闭，就定义了一个对偶类型的 Dolbeault 类，不要求其代表具有调和性质。由 (119.2)，它与非零调和代表 $\alpha$ 的积分为 $\|\alpha\|^2>0$，而 (119.1) 已证明该积分在改变任一边代表时不变。因此 $[*_E\alpha]$ 不可能为零类，否则可换成零代表使配对为零，矛盾。取该非零对偶类已经足以证明非退化性；再为它选择调和代表并非必要步骤。

</div>

<div data-mb-solution="ch119-ex05-answer" data-mb-for="ch119-ex05">

**119.5** 由 (119.4)，$H^n(X,L^{-1})^*\simeq H^0(X,K_X\otimes L)$，两者有限维，故维数相同。当 $X=\mathbb P^n$、$L=\mathcal O(n+1)$，$K_X=\mathcal O(-n-1)$，所以 $K_X\otimes L\simeq\mathcal O$，右边是常数函数空间，维数为 $1$。于是 $H^n(\mathbb P^n,\mathcal O(-n-1))$ 为一维而非零。这与 (119.5) 的低次数消失一致，但说明不能把消失范围扩展至 $q=n$。

</div>

[返回第一百一十九章习题](119_dolbeault_serre_duality_and_negative_bundles.md#习题)

## 第一百二十章

<div data-mb-solution="ch120-ex01-answer" data-mb-for="ch120-ex01">

**120.1** 在线丛纤维中固定一个单位向量 $e$，任意张量列可写成 $u_i=v_i e$，所以全体张量都可分解。曲率矩阵 $R_{i\bar j}$ 此时作用为标量 $r_{i\bar j}$，Nakano 二次型为 $\sum_{i,j}r_{i\bar j}v_i\bar v_j$，正是普通曲率 Hermitian 形式在底方向 $v$ 上的取值。Griffiths 正性只测试这种可分解张量，但它已覆盖全部张量，故三个条件等价。

</div>

<div data-mb-solution="ch120-ex02-answer" data-mb-for="ch120-ex02">

**120.2** 在正交外代数基上，每个基形式的反全纯指标集 $J$ 大小为 $q$。对固定 $i$，若 $i\notin J$ 则 $\bar I_i$ 送该形式到零，否则送到删去 $\bar z_i$ 因子的同范数基元素（仅差一个符号）。对所有含 $i$ 的不同 $J$，删去同一个 $i$ 后所得集合仍各不相同；全纯指标和纤维正交指标都不变，所以非零像仍两两正交。若 $u$ 的基展开系数为 $u_{I,J}$，于是 $\|\bar I_i u\|^2=\sum_{I,J:i\in J}\|u_{I,J}\|^2$；对 $i$ 求和，每项恰计数 $q$ 次，得到 $q\|u\|^2$。

</div>

<div data-mb-solution="ch120-ex03-answer" data-mb-for="ch120-ex03">

**120.3** 代入 (120.1) 给 $Q(u)=\sum_i\lambda_i\|u_i\|^2$。若所有 $\lambda_i>0$，该二次型严格正。由 (120.3)，在 $(n,q)$ 形式上曲率算子为 $\sum_i\lambda_i\bar E_i\bar I_i$，在反全纯指标集为 $J$ 的基元素上特征值为 $\sum_{i\in J}\lambda_i$，且纤维方向不起额外作用。这个值与 (118.5) 在 $p=n$ 的线丛情形完全相同。

</div>

<div data-mb-solution="ch120-ex04-answer" data-mb-for="ch120-ex04">

**120.4** 直和度量的 Chern 联络及曲率为两个分量的分块直和，因为局部度量矩阵分块，$H^{-1}\partial H$ 也分块。对任意张量 $u_i=(v_i,w_i)$，有 $Q_{E_1\oplus E_2}(u)=Q_{E_1}(v)+Q_{E_2}(w)$。非零 $u$ 至少有一个分量张量非零，对应二次型严格正，另一个非负，故直和 Nakano 正。若底空间为紧 Kähler 流形，定理 (120.6) 给 $H^q(X,K_X\otimes(E_1\oplus E_2))=0$ 对所有 $q>0$ 成立。

</div>

<div data-mb-solution="ch120-ex05-answer" data-mb-for="ch120-ex05">

**120.5** 张量积度量下，曲率为两因子曲率作用之和。当线丛 $L$ 在底点选择单位框架时，纤维 $E\otimes L$ 可与 $E$ 等距识别，其曲率矩阵为 $R^E_{i\bar j}+r^L_{i\bar j}I_E$。二次型为 $Q_E(u)+\sum_{i,j}r^L_{i\bar j}\langle u_i,u_j\rangle$。第一项非负；严格正的线丛曲率可在底空间单位基下对角化为各 $\lambda_i>0$，第二项即 $\sum_i\lambda_i\|u_i\|^2>0$ 对任意非零张量成立。故张量积 Nakano 正，若底空间紧 Kähler，则 $H^q(X,K_X\otimes E\otimes L)=0$ 对 $q>0$ 成立。

</div>

[返回第一百二十章习题](120_nakano_positivity_and_vector_bundle_vanishing.md#习题)

## 第一百二十一章

<div data-mb-solution="ch121-ex01-answer" data-mb-for="ch121-ex01">

**121.1** 令 $u_i=v_iw$，(121.1) 的单位项给 $\|v\|^2\|w\|^2$；矩阵单位满足 $(E_{ij}w)_k=\delta_{ik}w_j$，因此其贡献为 $a\sum_{i,j}v_i\bar v_jw_j\bar w_i=a|\sum_i v_i\bar w_i|^2$。两者之和对非零的 $v,w$ 严格正。对反对称张量 $u_{12}=1,u_{21}=-1$、其余零，平方项为 $2$，交换项的和为 $-2a$，故 $Q=2-2a$。若 $a>1$，它严格负；若 $a=1$，则该方向取零。事实上 $a=1$ 时 $Q(u)=\frac12\sum_{i,j}|u_{ij}+u_{ji}|^2\ge0$，所以此张量不再提供 Nakano 负方向，而仍妨碍严格正性。

</div>

<div data-mb-solution="ch121-ex02-answer" data-mb-for="ch121-ex02">

**121.2** 此处 $\operatorname{tr}I_2=2$ 且 $\operatorname{tr} E_{ij}=\delta_{ij}$，故 $\operatorname{tr}R_{i\bar j}=(2+a)\delta_{ij}$。扭转后曲率矩阵为 $(3+a)\delta_{ij}I_2+aE_{ij}$，相应二次型
$$
                    Q'(u)=(3+a)\sum_{i,j}|u_{ij}|^2
                                      +a\sum_{i,j}u_{ij}\bar u_{ji}.
$$
交换项为实数，且由 Cauchy–Schwarz，其绝对值不超过 $\sum_{i,j}|u_{ij}|^2$。因为 $a>1$，$Q'(u)\ge3\sum_{i,j}|u_{ij}|^2>0$ 对非零张量成立。这独立验证了该例中扭转后的 Nakano 正性。

</div>

<div data-mb-solution="ch121-ex03-answer" data-mb-for="ch121-ex03">

**121.3** 单个复坐标的概率密度是 $\pi^{-1}e^{-|w|^2}dV$，极坐标积分（令 $t=r^2$）得到 $\mathbb E|w|^{2m}=\int_0^\infty t^m e^{-t}\,dt$。通过分部积分，当 $m$ 是非负整数时该积分为 $m!$。特别地 $m=1$ 给 $1$，$m=2$ 给 $2$。对不同坐标 $i\ne j$，联合密度为各自密度的乘积，Fubini 给 $\mathbb E(|w_i|^2|w_j|^2)=\mathbb E|w_i|^2\,\mathbb E|w_j|^2=1$。

</div>

<div data-mb-solution="ch121-ex04-answer" data-mb-for="ch121-ex04">

**121.4** Gaussian 密度及 $\|w\|$ 在酉变换下不变。可用酉变换将 $u$ 化为 $(\|u\|,0,\ldots,0)$，故
$$
 \mathbb E(|\langle u,w\rangle|^2\|w\|^2)
  =\|u\|^2\left(\mathbb E|w_1|^4+
                            \sum_{j=2}^r\mathbb E|w_1|^2|w_j|^2\right)
  =(r+1)\|u\|^2.
$$
在定理 121.1 的严格 Griffiths 正性情形，曲率在每个可分解张量上的值至少是 $\eta\|v\|^2\|w\|^2$，取 $v_i=\langle u_i,w\rangle$ 后平均，得到 $\eta(r+1)\sum_i\|u_i\|^2$ 的下界。任意非零张量使此值严格正，所以扭转后为 Nakano 正，而不是仅仅半正。

</div>

<div data-mb-solution="ch121-ex05-answer" data-mb-for="ch121-ex05">

**121.5** 对秩一线丛，$\det L=L$，所以 $L\otimes\det L=L^{\otimes2}$；其张量度量的曲率为原曲率的两倍，保持正性。定理 121.1 和 Nakano 消失给紧 Kähler 流形上 $H^q(X,K_X\otimes L^{\otimes2})=0$ 对 $q>0$ 成立。因为线丛的 Griffiths 和 Nakano 正性本来就等价，直接的 Kodaira 消失定理甚至已经给 $H^q(X,K_X\otimes L)=0$ 而无需额外的 $L$ 因子。行列式扭转的必要价值在于高秩情形中两种正性可能不等价，而不是改进秩一的已有结论。

</div>

[返回第一百二十一章习题](121_griffiths_positivity_and_demailly_skoda_twist.md#习题)

## 第一百二十二章

<div data-mb-solution="ch122-ex01-answer" data-mb-for="ch122-ex01">

**122.1** 对局部光滑截面 $s\in S,q\in Q\simeq S^\perp$，$\langle s,q\rangle=0$。度量相容性使 $0=d\langle s,q\rangle=\langle P_QD_Es,q\rangle+\langle s,P_SD_Eq\rangle$，其中第二项按 Hermitian 约定共轭其形式系数。故 $P_SD_E|_Q=-(P_QD_E|_S)^*=-A^*$。由于 $S$ 为全纯子丛，$D_E^{0,1}=\bar\partial_E$ 保持 $S$ 的光滑截面（在全纯框架下仅对系数作 $\bar\partial$），故 $P_QD_E^{0,1}|_S=0$，这证明 $A$ 为 $(1,0)$ 形式。

</div>

<div data-mb-solution="ch122-ex02-answer" data-mb-for="ch122-ex02">

**122.2** 在光滑正交分裂中，$\operatorname{tr}R^E_{i\bar j}$ 等于两个对角块的迹之和。由 (122.2)，两诱导曲率的迹之和还包含 $-\operatorname{tr}_S(A_j^*A_i)+\operatorname{tr}_Q(A_iA_j^*)$。写矩阵元 $(A_i)_{\alpha a}$，这两个迹分别为 $\sum_{a,\alpha}\overline{(A_j)_{\alpha a}}(A_i)_{\alpha a}$ 和 $\sum_{\alpha,a}(A_i)_{\alpha a}\overline{(A_j)_{\alpha a}}$，相等，所以额外两项相消。无需两纤维维数相同。

</div>

<div data-mb-solution="ch122-ex03-answer" data-mb-for="ch122-ex03">

**122.3** 局部度量为 $h=1+|z|^{2m}$，曲率 $F_S=-\partial\bar\partial\log h$。令 $t=|z|^2$，径向函数 $u(t)$ 满足 $u_{z\bar z}=u'(t)+tu''(t)$，对 $u=\log(1+t^m)$ 得
$$
                F_S=-\frac{m^2|z|^{2m-2}}{(1+|z|^{2m})^2}\,
                                 dz\wedge d\bar z.
$$
$m=1$ 时曲率系数在原点为 $-1$；$m>1$ 时系数为零，所有原点切向量都是零方向。在 $z\ne0$ 始终严格负。这也反映图像映射 $z\mapsto z^m$ 在原点是否一阶变化。

</div>

<div data-mb-solution="ch122-ex04-answer" data-mb-for="ch122-ex04">

**122.4** 由第 122.4 节，$R^S=-W^*W$、$R^Q=WW^*$。对 $W=\operatorname{diag}(1,2)$，两矩阵分别为 $\operatorname{diag}(-1,-4)$ 与 $\operatorname{diag}(1,4)$，行列式对偶线丛的曲率系数为 $1+4=5$，无非零纤维零方向。对 $W'=\operatorname{diag}(1,0)$，两矩阵变为 $\operatorname{diag}(-1,0)$、$\operatorname{diag}(1,0)$，二者的核均为第二坐标直线；但行列式线丛系数仍为 $1$，不为零。

</div>

<div data-mb-solution="ch122-ex05-answer" data-mb-for="ch122-ex05">

**122.5** 若 $A=0$，则 (122.1) 的两个反向分块均为零，特别地 $D_E^{0,1}$ 保持 $S^\perp$。在商丛取局部全纯框架并作正交提升，其提升的 $\bar\partial_E$ 投影为零，且仍在 $S^\perp$ 中，因而等于零；故得到 $S^\perp$ 的局部全纯框架。反之若正交分裂全纯，则 $D_E^{0,1}$ 两个非对角块都为零；其中从 $Q$ 到 $S$ 的块为 $-A^*$，所以 $A=0$。此时两个曲率恰为环境曲率在相应分量的限制，不再有第二基本形式的平方项。

</div>

[返回第一百二十二章习题](122_hermitian_subbundles_and_quotient_curvature.md#习题)

## 第一百二十三章

<div data-mb-solution="ch123-ex01-answer" data-mb-for="ch123-ex01">

**123.1** 在 $z=0$，$f=(1,0,0)$、$f'=(0,1,0)$，故 (123.4) 为 $(1\cdot1-0)/1=1$。在 $z=1$，$f=(1,1,1)$、$f'=(0,1,2)$，于是 $\|f\|^2=3,\ \|f'\|^2=5,\ |\langle f',f\rangle|^2=9$，曲率系数为 $(15-9)/9=2/3$。

</div>

<div data-mb-solution="ch123-ex02-answer" data-mb-for="ch123-ex02">

**123.2** 在标准仿射图中度量势为 $\log(1+|z|^{2m})$，由径向微分有 $R_{z\bar z}=m^2|z|^{2m-2}/(1+|z|^{2m})^2$；另一仿射图给同样形式。$m=1$ 时 $\Phi$ 为恒等射影映射，同时分离点与方向，曲率处处严格正。$m>1$ 时在 $0,\infty$ 不浸入；任意非零有限 $z$ 与 $\zeta z$（$\zeta$ 为非平凡 $m$ 次单位根）具有相同射影像，因而不分离点。其它点局部导数非零，确为浸入点。

</div>

<div data-mb-solution="ch123-ex03-answer" data-mb-for="ch123-ex03">

**123.3** 唯一的生成截面 $s$ 处处非零，故 $(x,c)\mapsto cs(x)$ 给平凡线丛到 $L$ 的全纯同构，其逆由局部非零全纯系数之倒数给出。直接以 $s$ 为全局框架，则 $f=1$，(123.2) 给 $\|s\|^2_h=1$，曲率 $i\partial\bar\partial\log1=0$。若使用同一线性系的其它有限生成列表，其系数为常数，所得度量仅乘全局正常数，曲率仍为零。

</div>

<div data-mb-solution="ch123-ex04-answer" data-mb-for="ch123-ex04">

**123.4** 在 $X_0\ne0$ 图，度量势为 $u(z)=\log(1+\lambda^2|z|^2+|z|^4)$，因而 $u_{z\bar z}(0)=\lambda^2$。由于归一化 Fubini–Study 势 $\log(1+|z|^2)$ 在原点的曲率系数为 $1$，若整体曲率等于 $2\omega_{\mathrm{FS}}$ 就必须有 $\lambda^2=2$。另一方面若 $\lambda=\sqrt2$，势恰为 $2\log(1+|z|^2)$；曲率在仿射图中等于所求，并由光滑性延拓到整条射影直线。故充要条件为 $\lambda=\sqrt2$。

</div>

<div data-mb-solution="ch123-ex05-answer" data-mb-for="ch123-ex05">

**123.5** 不能。在所给例子中，仿射映射为 $z\mapsto[1:z^2:z^3]$；若有限 $z,w$ 像相同，则 $z^2=w^2,\ z^3=w^3$。当 $w=0$ 时 $z=0$；否则由 $(z^3/z^2)=(w^3/w^2)$ 得 $z=w$。无穷远像为 $[0:0:1]$，不同于每个有限点的像，所以整个映射单射，线性系分离点。截面无共同零点，但 $z=0$ 处两仿射坐标 $z^2,z^3$ 的导数都为零。由 (123.4)，诱导曲率在该点为零。单射不足以保证浸入，故须另外验证一阶方向分离。

</div>

[返回第一百二十三章习题](123_linear_systems_and_projective_metrics.md#习题)

## 第一百二十四章

<div data-mb-solution="ch124-ex01-answer" data-mb-for="ch124-ex01">

**124.1** 拉回为 $t^2-t^2w+t^3w^3=t^2(1-w+tw^3)$。在这一图中可整除 $t^2$，但在 $w=0,t=0$ 时括号非零，不能在全例外曲线邻域整除 $t^3$。另一图 $y=s,x=sv$ 给 $s^2(v^2-v+s)$，仍被 $s^2$ 整除。因此在整个例外曲线的除子意义下消失阶恰为 $2$；个别点处的括号可能额外消失，并不提高整体除子重数。

</div>

<div data-mb-solution="ch124-ex02-answer" data-mb-for="ch124-ex02">

**124.2** 若 $A$ 的零集为空，则紧性给 $A$ 的最小值 $\delta>0$，且 $c\ge-M$（取非负 $M$），选择整数 $m_0$ 使 $m_0\delta>M$ 即可。若零集非空，令 $K=\{c\le0\}$，它是紧集并与 $\{A=0\}$ 不交。若 $K$ 为空，任意正整数即满足结论；若不空，则 $A$ 在 $K$ 上有正最小值 $\delta$，仍选 $m_0\delta>M$。在 $K$ 上有 $mA+c\ge m_0\delta-M>0$，在补集上则 $c>0$ 且 $mA\ge0$。两部分均严格正。

</div>

<div data-mb-solution="ch124-ex03-answer" data-mb-for="ch124-ex03">

**124.3** 保留一次项意味着误差从总次数 $2$ 起，即 $r_1=2$；保留二次项则 $r_2=3$。典范丛的例外系数为 $n-1=2$，故正线丛为 $\pi^*(L^{\otimes m}\otimes K_X^{-1})\otimes\mathcal O_Y(-4E_1-5E_2)$。这两个正整数 $4,5$ 在沿各自例外除子的方向上为相应 FS 曲率的倍数。

</div>

<div data-mb-solution="ch124-ex04-answer" data-mb-for="ch124-ex04">

**124.4** $u$ 满足的是 $\bar\partial_{M_m}u=g$。用乘积求导法则及 $\bar\partial\tau_D=0$，得 $\bar\partial S=\bar\partial(\pi^*\widetilde\sigma)-\tau_Dg=0$，所以 $S$ 全纯；要求全局 $u$ 全纯反而一般与 $g\ne0$ 矛盾。各 $E_j$ 附近初始截面等于一个全纯多项式截面的拉回，故其 $\bar\partial$ 恒为零，定义的 $g$ 亦恒为零。在此邻域局部全纯框架下 $u$ 的系数满足普通 $\bar\partial u=0$，因而全纯。于是修正项 $\tau_Du$ 的消失阶至少为规定的 $r_j$，而不会影响低阶 Taylor 数据。

</div>

<div data-mb-solution="ch124-ex05-answer" data-mb-for="ch124-ex05">

**124.5** $\mathbb P^1$ 的 $\mathcal O(m)$ 全局截面在有限仿射图中对应次数至多 $m$ 的多项式。所求 Taylor 数据相当于规定模 $z^2$ 及模 $(z-1)^3$ 的余数。两多项式互素，由欧几里得算法得到 Bézout 恒等式 $uz^2+v(z-1)^3=1$。若给定两个余数 $A,B$，取 $A v(z-1)^3+Buz^2$ 即满足两余数条件，再模 $z^2(z-1)^3$ 取次数小于 $5$ 的余数，两个条件仍不改变。因此 $m=4$ 足够。数据空间维数为 $2+3=5$，当 $0\le m<4$ 时源空间维数 $m+1<5$，不可能对任意数据满射，所以最小 $m$ 恰为 $4$。

</div>

[返回第一百二十四章习题](124_positive_line_bundles_and_finite_jet_interpolation.md#习题)

## 第一百二十五章

<div data-mb-solution="ch125-ex01-answer" data-mb-for="ch125-ex01">

**125.1** 写 $f_j=s_{p,j}/s_{p,0}$，则 $f_j(z)=z_j+O(|z|^2)$。分别取 $d$ 次幂后，以 $s_{p,0}^d$ 归一化的仿射坐标为 $f_j^d$，当 $d\ge2$，它们在 $p$ 的一阶导数全部为零。使用混合乘积 $(s_{p,0}^d,s_{p,0}^{d-1}s_{p,1},\ldots)$ 后，同样归一化得到的仍是 $f_j$，故在 $p$ 的微分为恒等矩阵，保留浸入性。

</div>

<div data-mb-solution="ch125-ex02-answer" data-mb-for="ch125-ex02">

**125.2** 若两个乘积向量代表同一射影点，比较首末分量，$a=0$ 当且仅当 $c=0$。若 $a=c=0$，原射影点均为 $[0:1]$。若 $a,c$ 非零，由前两个分量的比值可得 $b/a=d/c$，即原射影点相同。故不同的原点不会被合并。若只取两端 $(a^m,b^m)$，当 $m>1$ 时选 $[a:b]=[1:1]$、$[c:d]=[1:\zeta]$，其中 $\zeta\ne1,\zeta^m=1$，则原点不同但两端均为 $[1:1]$；这证明中间单项式不能任意省略。

</div>

<div data-mb-solution="ch125-ex03-answer" data-mb-for="ch125-ex03">

**125.3** 令 $W=\bigcup_i U_i\times U_i$，它是对角线的开邻域。所有未分离的异点对必须属于紧集 $C=(X\times X)\setminus W$。它们正是 $C$ 与闭集 $(\Phi\times\Phi)^{-1}(\Delta_{\mathbb P^N})$ 的交，其中目标对角线因射影空间 Hausdorff 而闭，所以该异点对集合紧。对其中任一点对选用两点插值给不同截面取值，使对应的 $2$ 阶行列式非零；这个条件在相对开邻域保持成立。这些邻域覆盖紧集，故可以取有限子覆盖。也可以如正文那样直接覆盖整个 $C$，虽然其中可能包含已分离的点对。

</div>

<div data-mb-solution="ch125-ex04-answer" data-mb-for="ch125-ex04">

**125.4** 分别取 $N_0=12,N_1=7,N_2=8$。由于 $L^{\otimes3}$ 无基点，任何一个已知无基点幂再乘 $L^{\otimes3}$ 的适当正幂仍无基点。所以对每个 $m\ge12$，可按剩余类写成 $m=N_r+3\ell$，其中 $\ell\ge0$；于是均无基点。再利用 $L^{\otimes3}$ 给嵌入以及第 125.4 节乘积准则，所有 $m\ge15$ 的 $L^{\otimes m}=L^{\otimes3}\otimes L^{\otimes(m-3)}$ 均具有嵌入线性系。因此 $15$ 是一个保证阈值；不声称最小。

</div>

<div data-mb-solution="ch125-ex05-answer" data-mb-for="ch125-ex05">

**125.5** 射影空间的 $\mathcal O(1)$ 标准度量曲率为 Fubini–Study 形式，故其拉回曲率为 $\iota^*\omega_{\mathrm{FS}}$。对任何非零切向量 $v$，因为 $\iota$ 浸入，$d\iota(v)\ne0$，Fubini–Study 的严格正性给拉回曲率严格正。原齐次坐标截面拉回形成无基点线性系且其映射就是 $\iota$。对正整数 $m$，取它们全部次数 $m$ 的乘积，映射就是 $\iota$ 后复合 Veronese 嵌入；后者的单射和浸入已见第 123.4 节，两嵌入复合仍为嵌入。所以任意正幂皆具有所需线性系。

</div>

[返回第一百二十五章习题](125_kodaira_embedding_by_compactness.md#习题)

## 第一百二十六章

<div data-mb-solution="ch126-ex01-answer" data-mb-for="ch126-ex01">

**126.1** 将形式拉回 $\mathbb C^g$，可写作 $\sum_j f_j(z)dz_j$，每个 $f_j$ 全纯。作为从商拉回的形式，它在平移 $z\mapsto z+\lambda$ 下不变，而 $dz_j$ 平移不变，因此 $f_j$ 是格周期函数。它在紧基本平行多面体上有界，所以全空间有界。依次固定其它坐标，在每条坐标复直线上用 Liouville 定理，得到每个 $f_j$ 为常数。反向显然，常系数形式均下降为全纯形式。

</div>

<div data-mb-solution="ch126-ex02-answer" data-mb-for="ch126-ex02">

**126.2** 由 (126.1)，$h^{2,1}=\binom32\binom31=9$，$h^{1,1}=3^2=9$，$h^{3,0}=\binom33\binom30=1$。实环面实维为 $6$，故 $b_3=\binom63=20$；Hodge 求和为 $h^{3,0}+h^{2,1}+h^{1,2}+h^{0,3}=1+9+9+1=20$，一致。

</div>

<div data-mb-solution="ch126-ex03-answer" data-mb-for="ch126-ex03">

**126.3** 由于系数为整数，坐标二维子环面上的周期均为整数，故是整类。记实基向量为 $e_a=\partial_{x_a}$；$J^*dx_1=-dx_2,\ J^*dx_2=dx_1$，同理 $J^*dx_3=-dx_4,\ J^*dx_4=dx_3$。于是 $J^*\eta=dx_2\wedge dx_4+dx_1\wedge dx_3=\eta$，由 (126.3) 为 $(1,1)$ 型。但 $\eta(e_1,Je_1)=\eta(e_1,e_2)=0$，所以不严格正；实际上 $\eta(e_1+e_4,J(e_1+e_4))=\eta(e_1+e_4,e_2-e_3)=-2$，甚至不半正。

</div>

<div data-mb-solution="ch126-ex04-answer" data-mb-for="ch126-ex04">

**126.4** 由第 126.1 节，固定零点的全纯自映射为 $z\mapsto az$，其中 $a\Lambda\subset\Lambda$。代 $1\in\Lambda$ 得 $a=m+in$，$m,n\in\mathbb Z$；反向此种 $a$ 自动使 $ai=-n+im\in\Lambda$，故全部固定零点自映射恰由 Gaussian 整数给出。它是自同构当且仅当格映射有整数逆，矩阵为 $\left(\begin{smallmatrix}m&-n\\n&m\end{smallmatrix}\right)$、行列式为 $m^2+n^2$，故自同构当且仅当 $m^2+n^2=1$，即 $a\in\{1,-1,i,-i\}$。

</div>

<div data-mb-solution="ch126-ex05-answer" data-mb-for="ch126-ex05">

**126.5** 对两个因子本身的二维基本环面分别积分得到 $a,b$，其它混合二维坐标环面的周期为零，所以整性充要条件是 $a,b\in\mathbb Z$。在两因子方向分别测试，严格正性必须有 $a>0,b>0$；反之二者皆正时任意非零向量在至少一因子的分量非零，测试为严格正。因为 $\eta_1^2=\eta_2^2=0$ 且二形式楔积交换，$(a\eta_1+b\eta_2)^2=2ab\eta_1\wedge\eta_2$，积分为 $2ab$（复定向下各因子积分为 $1$）。

</div>

[返回第一百二十六章习题](126_complex_tori_flat_hodge_structure_and_periods.md#习题)

## 第一百二十七章

<div data-mb-solution="ch127-ex01-answer" data-mb-for="ch127-ex01">

**127.1** 由 $E(Jv,Jw)=E(v,w)$ 替换 $w$ 为 $Jw$，得 $E(Jv,w)=-E(v,Jw)$。故 $E(w,Jv)=-E(Jv,w)=E(v,Jw)$，实部对称，虚部交错，从而 $H(v,w)=\overline{H(w,v)}$。并有 $H(Jv,w)=E(v,w)+iE(v,Jw)=iH(v,w)$；结合实线性和共轭对称，第一变量复线性、第二变量共轭线性，且 $H(v,v)=E(v,Jv)>0$。反之若 $E=-\operatorname{Im}H$，则 $H(v,Jv)=H(v,iv)=-iH(v,v)$，故 $E(v,Jv)=H(v,v)$，并且 $E(Jv,Jw)=E(v,w)$ 来自 $H(iv,iw)=H(v,w)$。

</div>

<div data-mb-solution="ch127-ex02-answer" data-mb-for="ch127-ex02">

**127.2** 公式给 $\chi(m+n\tau)=(-1)^{dmn}$。设 $\lambda=1+2\tau,\mu=3+\tau$，则 $E(\lambda,\mu)=d(1\cdot1-2\cdot3)=-5d$，$\chi(\lambda)=(-1)^{2d}$、$\chi(\mu)=(-1)^{3d}$。右侧 $\chi(\lambda)\chi(\mu)(-1)^{E(\lambda,\mu)}=(-1)^{2d+3d-5d}=1$，左侧 $\chi(4+3\tau)=(-1)^{12d}=1$，相等（负幂的 $-1$ 仍为 $\pm1$）。

</div>

<div data-mb-solution="ch127-ex03-answer" data-mb-for="ch127-ex03">

**127.3** 因 $\chi(1)=\chi(i)=1$，$a_1(z)=\exp(\pi dz+\pi d/2)$，$a_i(z)=\exp(-\pi idz+\pi d/2)$。两条顺序的乘积 $a_i(z+1)a_1(z)$ 与 $a_1(z+i)a_i(z)$ 的比为 $\exp(-2\pi id)=1$，所以相等。对任意 $\lambda\in\Lambda$，$|a_\lambda(z)|^2=\exp(2\pi d\operatorname{Re}(z\bar\lambda)+\pi d|\lambda|^2)$。将它乘 $e^{-\pi d|z+\lambda|^2}$，利用 $|z+\lambda|^2=|z|^2+2\operatorname{Re}(z\bar\lambda)+|\lambda|^2$，得到 $e^{-\pi d|z|^2}$，正是 (127.5) 的不变性。

</div>

<div data-mb-solution="ch127-ex04-answer" data-mb-for="ch127-ex04">

**127.4** 整矩阵由权 $2,3,5$ 的二阶交错块组成，故行列式 $2^2\cdot3^2\cdot5^2=900$，不是整数单位，非主极化。第一陈形式为 $2\eta_1+3\eta_2+5\eta_3$，立方中只有三种不同二形式都出现的项非零；二形式交换无符号，因此系数为 $3!\cdot2\cdot3\cdot5=180$，而 $\int_T\eta_1\wedge\eta_2\wedge\eta_3=1$。所以顶次交数为 $180$。

</div>

<div data-mb-solution="ch127-ex05-answer" data-mb-for="ch127-ex05">

**127.5** 在第 127.1 节的代数步骤中，严格正性只用于推出 $H(v,v)>0$；若原式半正，则同样得到 Hermitian 型且 $H(v,v)\ge0$。半特征 $\chi$ 的构造和群作用检查只使用整数性及交错性，不要求非退化。度量 (127.5) 的指数始终为实数，故是处处严格正的纤维范数，即使 $H$ 退化也不影响线丛度量本身的非退化。曲率计算 (127.6) 仍给原半正形式 $E$。例如两个椭圆环面的乘积上取 $E=\eta_1$（只取第一因子的单位周期形式），它非零、整且半正，沿第二因子切向量测试为零。Kodaira 嵌入的前提是线丛存在严格正曲率；这一度量不提供该前提，更不能由此直接推出所构造线丛的高幂给嵌入。例中的环面本身可借另一严格正形式 $\eta_1+\eta_2$ 证明射影性，二者并不冲突。

</div>

[返回第一百二十七章习题](127_riemann_forms_and_polarized_complex_tori.md#习题)

## 第一百二十八章

<div data-mb-solution="ch128-ex01-answer" data-mb-for="ch128-ex01">

**128.1** 由 $E(e_i,f_j)=\delta_{ij}$，$E(e,f)=1$，$E(x,f)=E(e_2,f_1)=0$，$E(x,e)=E(f_1+2f_2,e_1+e_2)=-3$。故 $x_\perp=x-3f_1=e_2-2f_1+2f_2$。此时 $E(x_\perp,f)=0$，且 $E(x_\perp,e)=2-2=0$，验证了整数正交分解。

</div>

<div data-mb-solution="ch128-ex02-answer" data-mb-for="ch128-ex02">

**128.2** $\Omega$ 对称，虚部为 $\operatorname{diag}(1,2)>0$，所以属于 $\mathfrak H_2$，$G=Y^{-1}=\operatorname{diag}(1,1/2)$。按 (128.4) 或直接用标准辛基，$E(e_1+f_2,e_2+f_1)=E(e_1,f_1)+E(f_2,e_2)=1-1=0$，其余两项均为零。

</div>

<div data-mb-solution="ch128-ex03-answer" data-mb-for="ch128-ex03">

**128.3** 虽然 $\operatorname{Im}\Omega=I$ 严格正，但实部 $X=\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$ 不对称，故 $\Omega$ 不满足 (128.3)。此时 $f_1=ie_1,\ f_2=e_1+ie_2$，按 (128.2) 计算 $E(f_1,f_2)=0-e_1^{\mathsf T}e_1=-1$。因此后半周期不是各向同性的，违背 (128.1)，所以在所给标准基下不能成为主极化的归一化周期矩阵。这不排除该格的环面具有其它基或其它极化。

</div>

<div data-mb-solution="ch128-ex04-answer" data-mb-for="ch128-ex04">

**128.4** $-(2+i)^{-1}=-(2-i)/5=-2/5+i/5$，虚部 $1/5>0$。原格基 $e,f$ 满足 $E(e,f)=1$，变换为 $e'=f,\ f'=-e$ 后，$E(e',f')=-E(f,e)=E(e,f)=1$，故主极化的基本格交数未改变。这个变换的矩阵行列式为 $1$，确是整数辛基变化。

</div>

<div data-mb-solution="ch128-ex05-answer" data-mb-for="ch128-ex05">

**128.5** 对 $\Omega_1,\Omega_2\in\mathfrak H_g$ 和 $0\le t\le1$，凸组合 $\Omega_t=(1-t)\Omega_1+t\Omega_2$ 对称，其虚部满足对每个非零向量 $v$，$v^*(\operatorname{Im}\Omega_t)v=(1-t)v^*(\operatorname{Im}\Omega_1)v+t v^*(\operatorname{Im}\Omega_2)v>0$，故仍属于该空间。$g=4$ 时对称矩阵独立复参数数目为 $4\cdot5/2=10$，实维为 $20$。凸性只说明可用连续路径连接参数，并不说明路径对应同构；同构必须由保持格与极化的复线性映射实现。在固定标记的周期矩阵中，变换格的整数基只有可数种选择，每个给定环面可产生的这种矩阵至多可数，而 $\mathfrak H_4$ 有不可数多个点，因此不能全部同构为一个带主极化环面。

</div>

[返回第一百二十八章习题](128_principal_polarizations_and_siegel_period_matrices.md#习题)

## 第一百二十九章

<div data-mb-solution="ch129-ex01-answer" data-mb-for="ch129-ex01">

**129.1** $\theta(x;i)=\sum_{k\in\mathbb Z}e^{-\pi k^2}e^{2\pi i kx}=1+2\sum_{k\ge1}e^{-\pi k^2}\cos(2\pi kx)$。因为 $\sum_k e^{-\pi k^2}<\infty$，该级数在整个实轴上一致绝对收敛，故可逐项积分。区间 $[0,1]$ 上每个非零整数频率积分为零，常数项积分为 $1$，所以总积分为 $1$。

</div>

<div data-mb-solution="ch129-ex02-answer" data-mb-for="ch129-ex02">

**129.2** 代入 Fourier 级数，左侧频率 $k$ 的系数是 $b_k e^{2\pi i k^{\mathsf T}\Omega n}$。右侧原频率 $k+\ell n$ 乘因子 $e^{-2\pi i\ell n^{\mathsf T}z}$ 后成为频率 $k$，系数是 $e^{-\pi i\ell n^{\mathsf T}\Omega n}b_{k+\ell n}$。系数唯一性给 (129.6)。当 $g=1,\ell=2$，偶数类支持 $k\equiv0\pmod2$，前三个按绝对值排序为 $0,2,-2$；奇数类支持 $k\equiv1\pmod2$，可取 $1,-1,3$（也可换第三项为 $-3$）。这些频率的指数系数均非零。

</div>

<div data-mb-solution="ch129-ex03-answer" data-mb-for="ch129-ex03">

**129.3** 代入 $\Omega$ 的对角形式，指数拆为各自仅含 $k_1,z_1,\tau_1$ 和 $k_2,z_2,\tau_2$ 的两项之和。由双重级数绝对收敛，可将求和分离为乘积：
$$
       \theta((z_1,z_2);\Omega)
          =\theta(z_1;\tau_1)\theta(z_2;\tau_2).
$$
截面基按模 $3$ 的两个坐标分别选剩余类，总共有 $3^2=9$ 种，由 (129.8) 得 $h^0(T,L^{\otimes3})=9$。

</div>

<div data-mb-solution="ch129-ex04-answer" data-mb-for="ch129-ex04">

**129.4** 在 $\theta(-z;\Omega)$ 的绝对收敛级数中作 $k\mapsto-k$，二次项 $k^{\mathsf T}\Omega k$ 不变，而线性项符号恢复，故等于 $\theta(z;\Omega)$。对于 (129.7) 同样换指标，原来的 $k\equiv r$ 变成新指标 $-k\equiv-r$，所以 $\theta_{\ell,r}(-z;\Omega)=\theta_{\ell,-r}(z;\Omega)$。当 $r\equiv-r$ 时对应截面函数为偶函数。

</div>

<div data-mb-solution="ch129-ex05-answer" data-mb-for="ch129-ex05">

**129.5** 设 $f$ 是非零截面的对应整函数，取 $h=f'/f$。由 (129.5) 得 $h(z+1)=h(z)$、$h(z+\tau)=h(z)-2\pi i\ell$。截面的零点在紧环面上为有限集（局部非零全纯函数的零点离散，且零点集闭），故可取无边界零点的基本平行四边形，以逆时针方向积分。两条斜边积分相消，底边和顶边之和为 $\int_0^1(h(z+t)-h(z+t+\tau))\,dt=2\pi i\ell$，由辩值原理得到恰 $\ell$ 个零点按重数计。在 $\tau=a+ib$ 规范下，(129.3) 等于 $\frac{i}{2b}dz\wedge d\bar z=dx\wedge dy$（格坐标），在环面上的积分为 $1$；$\ell$ 次幂的曲率倍增为 $\ell$ 倍，故 $\int_T c_1(L^{\otimes\ell})=\ell$，与零点计数一致。

</div>

[返回第一百二十九章习题](129_theta_functions_and_line_bundle_sections.md#习题)

## 第一百三十章

<div data-mb-solution="ch130-ex01-answer" data-mb-for="ch130-ex01">

**130.1** 在覆盖空间上，两平凡丛的张量积的格作用因子是 $\rho(\lambda)\rho(\lambda)^{-1}=1$，所以常数单位张量框架下降为全局全纯非零框架，给 $L_\rho\otimes L_{\rho^{-1}}\simeq\mathcal O_T$。若 $\rho=1$，$L_\rho$ 自身也由常数框架平凡化。反之全纯平凡线丛有非零全纯截面，其对应整函数 $f$ 满足 $f(z+\lambda)=\rho(\lambda)f(z)$，由于 $\rho$ 酉，模有界周期，Liouville 给非零常数，故 $\rho=1$。

</div>

<div data-mb-solution="ch130-ex02-answer" data-mb-for="ch130-ex02">

**130.2** 格由 $1,i$ 生成，所以字符平凡当且仅当 $a,b\in\mathbb Z$。由第 130.2 节，这也是存在非零全纯截面的充要条件。正整数 $m$ 次张量幂对应字符 $\rho^m$，在 $1,i$ 上分别为 $e^{2\pi i ma},e^{2\pi i mb}$，所以它平凡当且仅当 $ma,mb\in\mathbb Z$。例如 $a=1/2,b=0$ 时原线丛非平凡，但二次幂平凡。

</div>

<div data-mb-solution="ch130-ex03-answer" data-mb-for="ch130-ex03">

**130.3** 由 $z=x+iy$ 得 $dx=(dz+d\bar z)/2$、$dy=(dz-d\bar z)/(2i)$，故 $(dx)^{0,1}=d\bar z/2$、$(dy)^{0,1}=i\,d\bar z/2$。整数实一形式由 $dx,dy$ 生成，其像为 $(\mathbb Z+i\mathbb Z)d\bar z/2$。认 $d\bar z$ 为一维复向量空间的基，(130.2) 给 $\mathbb C/(\tfrac12\mathbb Z+\tfrac i2\mathbb Z)$，通过乘 $2$ 与原平方椭圆环面同构。这里指数正合列取 $\exp(2\pi i\,\cdot)$ 的规范。

</div>

<div data-mb-solution="ch130-ex04-answer" data-mb-for="ch130-ex04">

**130.4** 第一陈类的加性给 $c_1(L_1\otimes L_2^{-1})=0$，由 $dd^c$ 引理改度量可使其 Chern 曲率为零。因此比丛唯一写成酉字符线丛 $L_\rho$。二者全纯同构当且仅当比丛全纯平凡，按第 130.2 节当且仅当 $\rho(\lambda)=1$ 对所有 $\lambda\in\Lambda$；实际只需在一个整数格基上检测这些因子即可。

</div>

<div data-mb-solution="ch130-ex05-answer" data-mb-for="ch130-ex05">

**130.5** 取 $L$ 的正曲率度量与 $L_\rho$ 的平坦度量，诱导张量度量的曲率为 $F_L+F_{L_\rho}=F_L$，所以严格正。复环面 $K_T$ 平凡且为紧 Kähler 流形，对任意整数 $m>0$，$(L\otimes L_\rho)^{\otimes m}$ 的曲率为原曲率乘 $m$，仍严格正；Kodaira 消失遂给 $H^q(T,(L\otimes L_\rho)^{\otimes m})=0$ 对 $q>0$。由 Kodaira 嵌入定理，它的所有充分高的正幂均有给全纯射影嵌入的有限线性系。不能由此声称单独 $L_\rho$ 有正曲率；它的曲率类本来为零。

</div>

[返回第一百三十章习题](130_flat_line_bundles_and_picard_torus.md#习题)

## 第一百三十一章

<div data-mb-solution="ch131-ex01-answer" data-mb-for="ch131-ex01">

**131.1** 代 $X=0,Y=sI$ 给 $J=\left(\begin{smallmatrix}0&-sI\\s^{-1}I&0\end{smallmatrix}\right)$，两个对角乘积为 $-I$，非对角块为零，故 $J^2=-I$。先求 $EJ=\left(\begin{smallmatrix}s^{-1}B&-sA\\s^{-1}C&sB^{\mathsf T}\end{smallmatrix}\right)$，再左乘 $J^{\mathsf T}$，得 $\left(\begin{smallmatrix}s^{-2}C&B^{\mathsf T}\\-B&s^2A\end{smallmatrix}\right)$。当 $s=1$ 时 (131.2) 给 $A=C$ 及 $B=B^{\mathsf T}$，当 $s=2$ 时给 $A=C/4$。联立 $A=C$ 与 $A=C/4$ 得 $A=C=0$，而 $B$ 对称。

</div>

<div data-mb-solution="ch131-ex02-answer" data-mb-for="ch131-ex02">

**131.2** $E$ 的分块为 $A=C=0,B=I$，(131.3) 成为 $Y^{\mathsf T}=Y$，对该正对角矩阵成立，故 (131.2) 成立，是整数 $(1,1)$ 形式。对实向量 $v=(x,y)$，$Jv=(-Yy,Y^{-1}x)$，所以 $E(v,Jv)=x^{\mathsf T}Y^{-1}x+y^{\mathsf T}Yy$；两个矩阵均正定，对 $(x,y)\ne0$ 严格正。因此该例具有 Riemann 形式，甚至是主极化环面。

</div>

<div data-mb-solution="ch131-ex03-answer" data-mb-for="ch131-ex03">

**131.3** 由于 $B=I$，(131.3) 要求 $Y^{\mathsf T}=Y$，而所给矩阵不对称，故标准 $E$ 不是 $(1,1)$ 型。另一个具体核对是 $J^{\mathsf T}EJ$ 的右上块 $Y^{-\mathsf T}Y$ 等于 $\left(\begin{smallmatrix}1&1\\-1&0\end{smallmatrix}\right)$，不是 $I$。不过射影性只要求存在某个满足正性与整性条件的交错矩阵，并不要求指定的这一矩阵满足条件；其它 $E$ 仍有可能，故这一项失败不能证明非射影。

</div>

<div data-mb-solution="ch131-ex04-answer" data-mb-for="ch131-ex04">

**131.4** 对任一非零整数交错矩阵，清除 (131.2) 分母后至少有一个非零多项式（第 131.2 节），其系数为整数，因为 $E$ 的矩阵为整数，$Y^{-1}$ 的分子为余子式。条目代数无关意味着任何非零有理系数多项式都不能在这些条目处取零值。因此不存在该类型的非零 $E$，由 Riemann 形式判据环面非射影。为证明存在性，考虑所有非零有理系数多项式：它们可数，而每个零集的补为开稠密集。由 Baire 定理，在非空开集 $\mathcal U$ 内它们的交稠密且非空；其中任一参数正满足代数无关条件。

</div>

<div data-mb-solution="ch131-ex05-answer" data-mb-for="ch131-ex05">

**131.5** 设 $\Phi:T\to\mathbb P^N$ 全纯。拉回齐次坐标截面得到 $L=\Phi^*\mathcal O(1)$ 的 $N+1$ 个全纯截面，且无共同零点。由假设 $L$ 的第一陈类为零，因此为某个酉字符线丛。无基点意味着至少有一个非零全局全纯截面，从而字符必平凡。选全局全纯非零框架，所有这些截面都变成紧连通环面上的全纯函数，即常数。于是 $\Phi$ 的齐次坐标为一组不全为零的常数，故 $\Phi$ 恒为常值。

</div>

[返回第一百三十一章习题](131_generic_nonprojective_complex_tori.md#习题)

## 第一百三十二章

<div data-mb-solution="ch132-ex01-answer" data-mb-for="ch132-ex01">

**132.1** 若公共向量的原型别分量为 $v\in T^{1,0}$ 与 $u\in T^{0,1}$，则分别从两个图像得 $v=\mu u$、$u=\bar\mu v$，故 $\|v\|\le\|\mu\|^2\|v\|$。因为 $\|\mu\|<1$，必 $v=u=0$。两图像各复维 $n$，和因此等于全部复化切丛。若 $a\in L_\mu$，则 $J_\mu a=-ia$，其共轭 $\bar a$ 在另一图像中，$J_\mu\bar a=i\bar a=\overline{J_\mu a}$；在另一分量同理。故 $J_\mu$ 与共轭交换，保持实向量子空间，且平方在两个分量上皆为 $-I$，得到实殆复结构。

</div>

<div data-mb-solution="ch132-ex02-answer" data-mb-for="ch132-ex02">

**132.2** 有 $\mu=\varepsilon\bar z_2d\bar z_1\otimes\partial_{z_1}$，所以 $\bar\partial\mu=\varepsilon d\bar z_2\wedge d\bar z_1\otimes\partial_{z_1}=-\varepsilon d\bar z_1\wedge d\bar z_2\otimes\partial_{z_1}$。第二个向量场系数为零，故 $B(\mu)=0$。当 $\varepsilon\ne0$ 时可积方程不成立，假设范数足够小仅保证殆复结构存在，但不能保证可积；若 $\varepsilon=0$，退化为原可积结构。

</div>

<div data-mb-solution="ch132-ex03-answer" data-mb-for="ch132-ex03">

**132.3** $w=z-a\bar z$，共轭为 $\bar w=\bar z-\bar a z$。相加 $w+a\bar w=(1-|a|^2)z$，故逆为 $z=(w+a\bar w)/(1-|a|^2)$。若 $a=u+iv,z=x+iy$，则 $w=((1-u)x-vy)+i(-vx+(1+u)y)$，实矩阵 $\left(\begin{smallmatrix}1-u&-v\\-v&1+u\end{smallmatrix}\right)$ 的行列式为 $1-u^2-v^2=1-|a|^2>0$，与逆存在相符。

</div>

<div data-mb-solution="ch132-ex04-answer" data-mb-for="ch132-ex04">

**132.4** 新格由原来 $1,i$ 的像 $1-a,i-a\bar i=i(1+a)$ 生成，所以新格是 $(1-a)\mathbb Z+i(1+a)\mathbb Z$。两系数的实比例均为正，用非零复线性缩放除以 $1-a$，得到 $\mathbb Z+\tau_a\mathbb Z$，其中 $\tau_a=i(1+a)/(1-a)$，虚部为 $(1+a)/(1-a)>0$。$a=0$ 恢复原平方格。

</div>

<div data-mb-solution="ch132-ex05-answer" data-mb-for="ch132-ex05">

**132.5** 两个向量场系数均全纯，故 $\bar\partial\mu=0$；但
$$
        B(\mu)_{\bar1\bar2}
              =\varepsilon^2[z_2\partial_{z_1},z_1\partial_{z_2}]
              =\varepsilon^2(z_2\partial_{z_2}-z_1\partial_{z_1}).
$$
当 $\varepsilon\ne0$ 时这在任何包含原点的开邻域内都不是恒零函数，故可积方程不能在邻域成立。范数可通过缩小邻域或参数而满足小于 $1$，所以是真正的非可积殆复结构例子，而非图像线性代数失效。

</div>

[返回第一百三十二章习题](132_beltrami_differentials_and_integrability.md#习题)

## 第一百三十三章

<div data-mb-solution="ch133-ex01-answer" data-mb-for="ch133-ex01">

**133.1** 写 $\xi=\sum_a\xi^a\partial_{z_a}$、$\bar\xi=\sum_a\overline{\xi^a}\partial_{\bar z_a}$。坐标向量场交换，因而
$$
          [W,\partial_{\bar z_j}]
              =-\sum_a(\partial_{\bar z_j}\xi^a)\partial_{z_a}
                    -\sum_a(\partial_{\bar z_j}\overline{\xi^a})\partial_{\bar z_a}.
$$
第一和是 $(1,0)$ 分量，第二和是 $(0,1)$ 分量。拉回框架的后一分量改变其到原 $T^{0,1}$ 的投影矩阵为 $I+O(t)$，将框架乘此矩阵的逆以归一化，仍不改变已含 $t$ 的第一分量的一阶系数。故图像系数 $\alpha_{\bar j}=-\sum_a\partial_{\bar z_j}\xi^a\partial_{z_a}$，即 $\alpha=-\bar\partial\xi$。

</div>

<div data-mb-solution="ch133-ex02-answer" data-mb-for="ch133-ex02">

**133.2** $\alpha=\bar\partial\xi$ 自动闭合，因为 $\bar\partial^2=0$。定义 $\gamma_{\bar j}=\tfrac12[\xi,\partial_{\bar z_j}\xi]$。对 $\bar\partial\gamma$ 展开，混合二阶导数相消，剩余
$$
 (\bar\partial\gamma)_{\bar j\bar k}
 =\tfrac12[\partial_{\bar z_j}\xi,\partial_{\bar z_k}\xi]
      -\tfrac12[\partial_{\bar z_k}\xi,\partial_{\bar z_j}\xi]
 =B(\alpha)_{\bar j\bar k}.
$$
因此取 $\beta=-\gamma$ 得 $\bar\partial\beta=-B(\alpha)$。由全纯换图系数和反全纯一形式系数的性质，$\gamma$ 是全局定义的张量；故这是全局解，不仅仅是局部公式。

</div>

<div data-mb-solution="ch133-ex03-answer" data-mb-for="ch133-ex03">

**133.3** 由于切丛全纯平凡秩 $4$，这两个空间的维数分别为 $4\binom41=16$ 和 $4\binom42=24$。每个一阶类有一个常系数代表，向量场系数之间括号为零，因此实际的障碍映射 $[\alpha]\mapsto[B(\alpha)]$ 在这些方向恒为零，虽然障碍值域本身非零。还可令 $\mu(t)=t\alpha$ 得可积的真实小变形。障碍空间非零只说明可能容纳障碍，不代表具体障碍必须非零。

</div>

<div data-mb-solution="ch133-ex04-answer" data-mb-for="ch133-ex04">

**133.4** 左平移为 $L_{(a,b,c)}(x,y,z)=(a+x,b+y,c+z+ay)$，其微分在坐标基上为 $dL(\partial_x)=\partial_{x'}$、$dL(\partial_y)=\partial_{y'}+a\partial_{z'}$、$dL(\partial_z)=\partial_{z'}$。所以 $X_1$、$X_3$ 分别映为同样的坐标场，而 $dL(X_2)=\partial_{y'}+(a+x)\partial_{z'}=\partial_{y'}+x'\partial_{z'}=X_2$。它们对 $\Gamma$ 左平移不变，故下降。计算得 $[X_1,X_2]=\partial_z=X_3$，$[X_1,X_3]=0$、$[X_2,X_3]=0$，反向由 Lie 括号反对称性决定。

</div>

<div data-mb-solution="ch133-ex05-answer" data-mb-for="ch133-ex05">

**133.5** $\bar\partial\alpha'=0$，因为 $X_1,X_3$ 全纯而两个环面一形式 $\bar\partial$ 闭。二次项为 $d\bar w_1\wedge d\bar w_2\otimes[X_1,X_3]=0$，故二阶障碍类为零，可以直接选 $\beta=0$。原例中 $[X_1,X_2]=X_3\ne0$，且其乘以环面的非零 Dolbeault 顶次反全纯形式后仍给非零上同调类，因此差异真正来自所选向量场的非交换 Lie 括号，而不是一阶闭合性。

</div>

[返回第一百三十三章习题](133_kodaira_spencer_classes_and_second_order_obstructions.md#习题)

## 第一百三十四章

<div data-mb-solution="ch134-ex01-answer" data-mb-for="ch134-ex01">

**134.1** 零次对象 $a$ 是单个 $(1,0)$ 向量场，(134.1) 给 $[a,a]$ 为其普通自 Lie 括号，等于零。一次对象 $a=\sum_jd\bar z_j\otimes a_j$ 的自括号为 $2\sum_{j<k}d\bar z_j\wedge d\bar z_k\otimes[a_j,a_k]$；普通括号反对称及楔积反对称给双重负号，所以不必为零。例如第 133.4 节的 $\alpha=d\bar w_1\otimes X_1+d\bar w_2\otimes X_2$ 满足 $[\alpha,\alpha]=2d\bar w_1\wedge d\bar w_2\otimes X_3\ne0$。

</div>

<div data-mb-solution="ch134-ex02-answer" data-mb-for="ch134-ex02">

**134.2** 所有 $\mu_i$ 次数都是一，故 $[\mu_i,\mu_j]=[\mu_j,\mu_i]$。当 $m=5$，配对指标是 $(1,4),(2,3),(3,2),(4,1)$，因此 $d\mu_5=-[\mu_1,\mu_4]-[\mu_2,\mu_3]$。当 $m=6$，配对为 $(1,5),(2,4),(3,3),(4,2),(5,1)$，故 $d\mu_6=-[\mu_1,\mu_5]-[\mu_2,\mu_4]-\tfrac12[\mu_3,\mu_3]$。对角配对只出现一次，因此保留因子 $1/2$。

</div>

<div data-mb-solution="ch134-ex03-answer" data-mb-for="ch134-ex03">

**134.3** 由分次 Leibniz，$d[\mu_1,\mu_2]=[d\mu_1,\mu_2]-[\mu_1,d\mu_2]=\tfrac12[\mu_1,[\mu_1,\mu_1]]$。而分次 Jacobi 给 $2[\mu_1,[\mu_1,\mu_1]]=[[\mu_1,\mu_1],\mu_1]=-[\mu_1,[\mu_1,\mu_1]]$，所以在特征零下三倍该式为零，原式为零。从而第三阶右端为闭形式，无需直接使用 (134.5)。

</div>

<div data-mb-solution="ch134-ex04-answer" data-mb-for="ch134-ex04">

**134.4** $d$ 从次数一映到次数二，$[\mu,\mu]$ 也为次数二；若 $\mathfrak g^2=0$，两项都为零，任何形式级数都满足 Maurer–Cartan 方程。对于真实光滑的 $\mu$，若图像满足非退化条件，则在复维一由 Newlander–Nirenberg 定理得到可积复结构。对于未证明收敛的形式级数，不能在非零参数处取它的值，只能断言每个 Taylor 系数满足方程；形式可积性并不额外保证解析收敛。

</div>

<div data-mb-solution="ch134-ex05-answer" data-mb-for="ch134-ex05">

**134.5** 因 $u=-d^*GQ$ 且 $v-u$ 满足 $d(v-u)=0$，由伴随定义 $\langle v-u,u\rangle=-\langle d(v-u),GQ\rangle=0$。从而 $v=u+(v-u)$ 是正交和，$\|v\|^2=\|u\|^2+\|v-u\|^2$。若 $\|v\|=\|u\|$，必 $v-u=0$，所以 $u$ 唯一达到最小范数。

</div>

[返回第一百三十四章习题](134_graded_brackets_and_formal_deformation_recursion.md#习题)

## 第一百三十五章

<div data-mb-solution="ch135-ex01-answer" data-mb-for="ch135-ex01">

**135.1** 对常系数体积形式，散度等于 $\partial_{z_1}u^1+\partial_{z_2}u^2$。$u$ 的散度 $1-1=0$，$v$ 的散度为零；括号 $[u,v]=-\partial_{z_1}$，所以 $\iota_{[u,v]}\Omega=-dz_2$。另一方面 $\iota_v\Omega=dz_2$，$\iota_u\iota_v\Omega=-z_2$，其 $\partial$ 恰为 $-dz_2$。两边相等，直接验证 (135.4) 的符号。

</div>

<div data-mb-solution="ch135-ex02-answer" data-mb-for="ch135-ex02">

**135.2** 用 (135.2) 取 $h=e^{z_1}$。对 $u$，散度为 $h^{-1}\partial_{z_1}h=1$。对 $v$，$hv^1=e^{z_1}e^{-z_1}=1$，其它分量为零，散度为零。相对于标准 $\Omega_0=dz_1\wedge dz_2$，第一场散度为零而第二场的散度为 $-e^{-z_1}\ne0$。可见换体积形式改变了乘积导数中的 $h$ 因子，故会改变体积保持规范。

</div>

<div data-mb-solution="ch135-ex03-answer" data-mb-for="ch135-ex03">

**135.3** 由 $dd^c$ 引理，对同时 $\partial,\bar\partial$ 闭的纯型形式，$\partial$ 恰当意味着存在 $(n-2,1)$ 型形式 $\eta$ 使 $F=\partial\bar\partial\eta$。令 $\zeta=\partial\eta$，则 $\bar\partial\zeta=\bar\partial\partial\eta=-F$，同时 $\partial\zeta=\partial^2\eta=0$。两条件同时满足，这正是递推中需要保留的规范。当型别越出可用范围时如 $n=1$，原 $F$ 已为零，可直接取 $\zeta=0$。

</div>

<div data-mb-solution="ch135-ex04-answer" data-mb-for="ch135-ex04">

**135.4** $n=3$，一次切丛值形式收缩顶次形式后为 $(2,1)$，故 $I_\Omega(\mu_m)$ 为 $(2,1)$；二次切丛值形式收缩后为 $(2,2)$，即 $I_\Omega(Q_m)$。两个向量场分别收缩 $\Omega$ 后全纯次数降低两次，再楔两个反全纯形式，故 $P(\mu_i,\mu_j)$ 为 $(1,2)$；$\eta_m$ 为 $(1,1)$。于是 $\partial\bar\partial\eta_m$ 为 $(2,2)$，可等于 $I_\Omega(Q_m)$；$\partial\eta_m$ 为 $(2,1)$，可等于 $I_\Omega(\mu_m)$。再施 $\bar\partial$ 得 $(2,2)$ 与前式匹配，而 $\partial^2\eta_m=0$。

</div>

<div data-mb-solution="ch135-ex05-answer" data-mb-for="ch135-ex05">

**135.5** 平坦 Hodge 计算给 $\alpha$ 的常系数代表，记其矩阵为 $M$。用标准体积形式 $dz_1\wedge dz_2\wedge dz_3$，$I_\Omega(\alpha)$ 也是常系数形式，故 $\partial$ 闭；同时各向量场系数为常系数，括号为零，所以 $\bar\partial\alpha=0$ 且 $[\alpha,\alpha]=0$。令 $\mu(t)=t\alpha$，Maurer–Cartan 余量严格为零，所有高阶系数可直接取零。若 $|t|$ 充分小使 $\|tM\|<1$，则实线性同构 $w=z-tM\bar z$ 给新复坐标和变换后的满格，产生真实的复环面族（第 133.3 节）。此处仅有一次项，天然收敛，且显式坐标验证了可积性；这正是与一般形式递推不同之处。

</div>

[返回第一百三十五章习题](135_tian_todorov_bracket_and_formal_unobstructedness.md#习题)

## 第一百三十六章

<div data-mb-solution="ch136-ex01-answer" data-mb-for="ch136-ex01">

**136.1** 若 $\|a\|\le r$，则 $\|T_h(a)\|\le r/2+Kr^2=r/2+r/4=3r/4\le r$。对球内 $a,b$，分解二次差为 $P(a-b,a)+P(b,a-b)$，得到 $\|T_h(a)-T_h(b)\|\le2Kr\|a-b\|=\tfrac12\|a-b\|$。所以为压缩常数至多 $1/2$ 的自映射，Banach 定理给球内唯一不动点。

</div>

<div data-mb-solution="ch136-ex02-answer" data-mb-for="ch136-ex02">

**136.2** 对 (136.3) 施 $\mathsf H$，由调和形式 $d$-闭，$\mathsf H d^*=0$，且 $\mathsf Hh=h$，故 $\mathsf H\mu=h$；再施 $d^*$，$d^*h=0$ 且 $(d^*)^2=0$，故 $d^*\mu=0$。反向两个条件只说明调和投影及余闭性，不直接规定 $d\mu$；用 Hodge 分解并交换 $G,d^*$，可由余闭性消去 $dd^*G\mu$，得到 $\mu=h+d^*Gd\mu$。只有再用 $d\mu=-[\mu,\mu]/2$，才成为 (136.3)。

</div>

<div data-mb-solution="ch136-ex03-answer" data-mb-for="ch136-ex03">

**136.3** 对 (136.5) 取范数，由 (136.2)，
$$
            \|R\|_{s-1}\le\|\kappa(h)\|_{s-1}
                                      +K'\|\mu\|_s\|R\|_{s-1}
                          \le\|\kappa(h)\|_{s-1}+\tfrac13\|R\|_{s-1}.
$$
移项得 $\tfrac23\|R\|_{s-1}\le\|\kappa(h)\|_{s-1}$，即所求上界。当 $\kappa(h)=0$，该式迫使 $R=0$，获得真正 Maurer–Cartan 方程。

</div>

<div data-mb-solution="ch136-ex04-answer" data-mb-for="ch136-ex04">

**136.4** 设 $\mu(t)=t\mu_1+t^2\mu_2+O(t^3)$。代 (136.3) 得 $\mu_1=h_1,\ \mu_2=-\tfrac12d^*G[h_1,h_1]$。故 $\kappa(t h_1)=\tfrac{t^2}{2}\mathsf H[h_1,h_1]+O(t^3)$。因 $h_1$ 调和从而闭，(134.5) 或第 133.2 节的闭性计算给 $[h_1,h_1]/2$ 为闭二次形式；调和投影正是其 Dolbeault 类的唯一调和代表。因此障碍映射的二次项等于上同调类 $[B(h_1)]$ 的调和代表，与此前的二阶障碍一致。

</div>

<div data-mb-solution="ch136-ex05-answer" data-mb-for="ch136-ex05">

**136.5** 在平坦环面，切丛用平凡全纯框架及平坦度量，$h$ 是常系数调和张量。由 (134.1) 其每个向量场系数都是常系数向量场，彼此交换，故 $[h,h]=0$。取 $\mu=h$ 即满足 (136.3)；当 $\|h\|_s$ 小于所选参数半径时，它在不动点球内，因而是唯一小解。$\kappa(h)=\mathsf H[h,h]/2=0$，这和此前显式变形复环面的结论相符。

</div>

[返回第一百三十六章习题](136_kuranishi_equation_and_sobolev_obstructions.md#习题)

## 第一百三十七章

<div data-mb-solution="ch137-ex01-answer" data-mb-for="ch137-ex01">

**137.1** 对 $a,b\in H^s$，括号因含一次微分，利用 $H^{s-1}$ 乘积估计连续落在 $H^{s-1}$。光滑丛同构 $I$ 为零阶算子，保持 $H^{s-1}$。$G_{\bar\partial}$ 为二阶椭圆逆，升至 $H^{s+1}$；$\Lambda$ 是光滑零阶算子，仍为 $H^{s+1}$；$\partial$ 降为 $H^s$；$I^{-1}$ 再保持 $H^s$。所以合成 $\mathcal P$ 连续双线性地从 $H^s\times H^s$ 映至 $H^s$，恰好补回括号损失的一阶导数，由各算子范数的乘积给出 (137.4) 的统一常数。

</div>

<div data-mb-solution="ch137-ex02-answer" data-mb-for="ch137-ex02">

**137.2** $b_2=K A^2=4/3$，$b_3=2KA b_2=16/9$，$b_4=K(2A b_3+b_2^2)=\tfrac13(64/9+16/9)=80/27$。Catalan 数 $C_1=1,C_2=2,C_3=5$，代 $C_{m-1}K^{m-1}A^m$ 分别为 $4/3,16/9,80/27$，一致。$4KA=8/3$，故由几何上界保证 $|t|<3/8$ 的收敛（不声称必为实际解的最大收敛圆盘）。

</div>

<div data-mb-solution="ch137-ex03-answer" data-mb-for="ch137-ex03">

**137.3** 在 $4KA|t|<1$ 时求和得到 $\|\mu(t)\|_s\le \sum_{m\ge1}A|t|(4KA|t|)^{m-1}=A|t|/(1-4KA|t|)$。于是 $\|\mu(t)\|_{C^0}\le C_0A|t|/(1-4KA|t|)$。若 $A>0$，选择
$$
                           |t|<\frac1{A(4K+C_0)}
$$
就有分母为正且 $C_0A|t|<1-4KA|t|$，所以点态范数小于 $1$，图像退化不会发生。若 $A=0$，$\mu(t)=0$，无此参数限制。

</div>

<div data-mb-solution="ch137-ex04-answer" data-mb-for="ch137-ex04">

**137.4** $\mu_1(h)=\alpha(h)$ 为线性，且 $\mathcal P$ 为复双线性。归纳若低阶 $\mu_i,\mu_j$ 分别为次数 $i,j$ 的齐次多项式，则 $\mathcal P(\mu_i(h),\mu_j(h))$ 是次数 $i+j$ 的齐次多项式；(137.5) 的各项次数均为 $m$，故 $\mu_m(h)$ 是次数 $m$。由 $\|\mu_m(h)\|_s\le C\|h\|(4KC\|h\|)^{m-1}$，在任一紧参数子球上有统一几何上界，故和为复全纯。高于一次的各齐次项在原点的微分均为零，总和的微分为 $\alpha$；由于 $\alpha(h)$ 被选作 $h$ 的上同调代表，诱导的 Kodaira–Spencer 微分正是恒等映射。

</div>

<div data-mb-solution="ch137-ex05-answer" data-mb-for="ch137-ex05">

**137.5** 总空间分布的局部框架由 $D_{\bar j}(h)$ 和 $\partial_{\bar h_l}$ 构成。底空间括号由逐参数可积方程得零；参数方向之间显然括号为零；混合括号为 $\sum_a(\partial_{\bar h_l}\mu^a_{\bar j})\partial_{z_a}$，因参数全纯依赖而为零。由 Lie 括号乘积法则，这些框架括号为零使全部分布闭合；在图像不退化及总空间系数的联合有限正则性足够时，Newlander–Nirenberg 定理给可积复结构。若只有逐参数可积而不要求全纯依赖，则混合括号可能有非零原 $(1,0)$ 分量；图像分布到原 $(0,1)$ 方向的投影为同构，故这种纯 $(1,0)$ 非零分量不能落在相应分布中，破坏总空间可积性。

</div>

[返回第一百三十七章习题](137_convergent_tian_todorov_majorants.md#习题)

## 第一百三十八章

<div data-mb-solution="ch138-ex01-answer" data-mb-for="ch138-ex01">

**138.1** $\theta_1=dz_1-a\,d\bar z_1,\ \theta_2=dz_2-b\,d\bar z_2$，所以
$$
     \Omega_\mu=dz_1\wedge dz_2
        -b\,dz_1\wedge d\bar z_2-a\,d\bar z_1\wedge dz_2
        +ab\,d\bar z_1\wedge d\bar z_2.
$$
第一项为原 $(2,0)$，中间两项为原 $(1,1)$，最后一项为原 $(0,2)$。其作为新 $(2,0)$ 形式并不要求这些原型别的非首项均为零。

</div>

<div data-mb-solution="ch138-ex02-answer" data-mb-for="ch138-ex02">

**138.2** 两个系数场仅第一个非零、且全纯，故 $\bar\partial\mu=B(\mu)=0$，新结构可积。但散度 $\partial_{z_1}\mu^1_{\bar1}=\varepsilon\ne0$，故体积规范失败。直接计算 $\Omega_\mu=(dz_1-\varepsilon z_1d\bar z_1)\wedge dz_2$，所以
$$
                    d\Omega_\mu=-\varepsilon dz_1\wedge d\bar z_1\wedge dz_2
                                      \ne0.
$$
这表明可积性虽成立，但原体积形式按图像转换所得的这一特定顶次形式不全纯；并不表示局部没有任何全纯非零顶次形式。

</div>

<div data-mb-solution="ch138-ex03-answer" data-mb-for="ch138-ex03">

**138.3** 同样 $\bar\partial\mu=0$、另一系数场为零，所以 $B(\mu)=0$，可积。此时 $\partial_{z_1}\mu^1_{\bar1}=\partial_{z_1}(\varepsilon z_2)=0$，体积规范成立。直接求 $\Omega_\mu=(dz_1-\varepsilon z_2d\bar z_1)\wedge dz_2$ 后，$d\Omega_\mu=-\varepsilon dz_2\wedge d\bar z_1\wedge dz_2=0$。与前题的差异恰为散度：可积性在二者均成立，只有规范不同。

</div>

<div data-mb-solution="ch138-ex04-answer" data-mb-for="ch138-ex04">

**138.4** 由 $w=z-M\bar z$，因 $M$ 常系数，$dw_a=dz_a-\sum_jM_{aj}d\bar z_j=\theta_a$，故 (138.2) 正为 $dw_1\wedge\cdots\wedge dw_g$。新格 \(\Lambda_M\) 的每个平移 $w\mapsto w+\lambda'$ 都是常量平移，$dw_a$ 保持不变，因此顶次楔积也保持不变，给新复环面的全局全纯体积形式。

</div>

<div data-mb-solution="ch138-ex05-answer" data-mb-for="ch138-ex05">

**138.5** $\iota_\mu=t\iota_\alpha+t^2\iota_\beta+O(t^3)$，代入有限指数得到
$$
       \Omega_\mu=\Omega-t\iota_\alpha\Omega
                  +t^2\left(\tfrac12\iota_\alpha^2\Omega-\iota_\beta\Omega\right)
                  +O(t^3).
$$
一次项为原 $(n-1,1)$ 型，二次项第一部分为 $(n-2,2)$、第二部分为 $(n-1,1)$（若型别超出范围则相应部分为零）。若族满足可积性和体积规范，由 (138.5) 得 $d\Omega_\mu(t)=0$ 对所有小 $t$ 成立；底空间外微分连续，通过参数求导或幂级数系数比较得到每个系数 $d$-闭，但不必各型别分量分别 $d$-闭。

</div>

[返回第一百三十八章习题](138_holomorphic_volume_forms_under_beltrami_deformation.md#习题)

## 第一百三十九章

<div data-mb-solution="ch139-ex01-answer" data-mb-for="ch139-ex01">

**139.1** 沿原周期 $1$，$\int dz=\int d\bar z=1$，故 $\int dw=1-a$；沿周期 $i$，$\int dz=i,\ \int d\bar z=-i$，故 $\int dw=i(1+a)$。用第一周期归一化得到 $\tau_a=i(1+a)/(1-a)$。其导数为 $2i/(1-a)^2$，在 $a=0$ 为 $2i\ne0$。这是顶次周期线能够检测该一阶方向的显式例子。

</div>

<div data-mb-solution="ch139-ex02-answer" data-mb-for="ch139-ex02">

**139.2** 取无零全纯顶次形式 $\Omega$，收缩给全纯丛同构 $T^{1,0}X\simeq\Omega_X^{n-1}$，并在 Dolbeault 复形层面给 (135.1) 的同构，所以 $H^{0,1}(X,T^{1,0}X)\simeq H^{n-1,1}(X)$，从而维数相等。复维 $3$ 的环面切丛平凡秩 $3$，左端维数为 $3h^{0,1}=9$，右端 $h^{2,1}=\binom32\binom31=9$，核对一致。

</div>

<div data-mb-solution="ch139-ex03-answer" data-mb-for="ch139-ex03">

**139.3** 令 $v(t)=[\Omega(t)]$，$f(0)\ne0$。新周期向量 $\widetilde v=fv$，导数 $\dot{\widetilde v}=f'(0)v(0)+f(0)\dot v(0)$。在商空间 $H/\ell$（$\ell=\mathbb Cv(0)$）中第一项消失；以 $\widetilde v(0)=f(0)v(0)$ 为输入，射影微分把它送到 $f(0)\dot v(0)\bmod\ell$，和原线性映射在该输入上的值完全相同，故周期线微分不变。实标记下任何非零参数标量缩放都不改变射影图像。

</div>

<div data-mb-solution="ch139-ex04-answer" data-mb-for="ch139-ex04">

**139.4** 记 $\theta_i(t)=dz_i-t\sum_k\alpha^i_{\bar k}d\bar z_k+O(t^2)$（沿实参数方向求导，以免共轭参数记号混淆），则 $\overline{\theta_j(t)}=d\bar z_j-t\sum_l\overline{\alpha^j_{\bar l}}dz_l+O(t^2)$。因而对系数 $c_{ij}(t)$，
$$
 \left.\frac{d}{dt}\left(c_{ij}(t)\theta_i(t)\wedge\overline{\theta_j(t)}\right)\right|_0
  =c'_{ij}(0)dz_i\wedge d\bar z_j
     -c_{ij}(0)\sum_k\alpha^i_{\bar k}d\bar z_k\wedge d\bar z_j
     -c_{ij}(0)\sum_l\overline{\alpha^j_{\bar l}}dz_i\wedge dz_l .
$$
三项分别为原 $(1,1),(0,2),(2,0)$，没有其它型别。复参数的两个偏导可由实方向线性组合，型别限制相同。

</div>

<div data-mb-solution="ch139-ex05-answer" data-mb-for="ch139-ex05">

**139.5** 在 $P(0)$ 处选射影仿射图，缩小域使 $P$ 落在 $\mathbb C^N$ 的这张图内。局部表示为全纯映射 $F:U'\to\mathbb C^N$，其导数 $A:\mathbb C^d\to\mathbb C^N$ 为单射。有限维线性代数给左逆 $L:\mathbb C^N\to\mathbb C^d$，$LA=I$。则 $LF$ 在原点的导数可逆，由全纯反函数定理在足够小邻域单射；若其中 $P(x)=P(y)$，即 $F(x)=F(y)$，则 $LF(x)=LF(y)$，所以 $x=y$。这个定理只在原点周围的邻域给逆，不能传递到整个 $U$；例如 $z\mapsto [1:e^z]$ 在 $0$ 的导数非零，但相差 $2\pi i$ 的点射影像相同。

</div>

[返回第一百三十九章习题](139_period_map_derivative_and_local_torelli.md#习题)

## 第一百四十章

<div data-mb-solution="ch140-ex01-answer" data-mb-for="ch140-ex01">

**140.1** 用标准 Hermitian 度量 $g=1$，$|s|_h^2=e^{-|z|^2}$。直接求 $L|s|^2=(|z|^2-1)e^{-|z|^2}$，故原点值为 $-1$。Chern 曲率系数由 $\phi=|z|^2$ 得 $R_{z\bar z}=1$。协变导数 $D's=-\bar z\,dz$ 在原点为零。因此 (140.2) 的右端在原点为 $0-1\cdot1=-1$，与直接求导相同。

</div>

<div data-mb-solution="ch140-ex02-answer" data-mb-for="ch140-ex02">

**140.2** 对任一全纯截面，(140.3) 的左端为非负积分，右端为非正积分，因此二者均为零。连续非负函数积分为零必处处为零，得 $D's=0$；又 $D''s=\bar\partial_Es=0$，故 $Ds=0$。同理由连续性，处处非正函数 $\langle\mathcal R_E s,s\rangle$ 的积分为零使其恒为零；在某个 $\mathcal R_E$ 负定的点 $p$，这一条件迫使 $s(p)=0$。平行截面沿路径由初值唯一决定，$X$ 连通，故 $s=0$ 处处。严格负定只用于在一点确定零初值，而全局半负已保证平行性。

</div>

<div data-mb-solution="ch140-ex03-answer" data-mb-for="ch140-ex03">

**140.3** 余切丛第二外幂的三个指标对为 $(1,2),(1,3),(2,3)$，对应曲率迹特征值分别为 $-(1+2)=-3,\ -(1+4)=-5,\ -(2+4)=-6$。第三外幂只有一个指标组 $(1,2,3)$，特征值为 $-(1+2+4)=-7$。这最后的负迹亦符合典范丛曲率为负 Ricci 形式的关系。

</div>

<div data-mb-solution="ch140-ex04-answer" data-mb-for="ch140-ex04">

**140.4** $A$ 是 $T^{1,0}\otimes T^{1,0*}$ 的全纯截面。Ricci 曲率为零使两个因子的曲率迹均为零，故端同态丛曲率迹为零；由 (140.3)，$A$ 平行。沿任意从 $p$ 到 $q$ 的路径，其切丛平行传输若为 $P:T_p^{1,0}\to T_q^{1,0}$，则 $A(q)=PA(p)P^{-1}$。相似矩阵有相同特征多项式；紧连通流形上的任意两点可用路径相连，所以特征多项式与点无关。

</div>

<div data-mb-solution="ch140-ex05-answer" data-mb-for="ch140-ex05">

**140.5** 全纯一形式是余切丛的全纯截面，Ricci 平坦使余切曲率迹为零，由 Bochner 恒等式它平行。度量相容意味着 $d|\eta|^2=2\operatorname{Re}\langle D\eta,\eta\rangle=0$，故其范数为常数；若它不是零截面，某点范数正，从而处处正。固定一点 $p$，每个闭路的 holonomy 传输均固定 $\eta(p)\ne0$，故 holonomy 的余切表示具有一个非零不变向量。等价地通过 Hermitian 对偶得到切表示中的一个非零不变向量。

</div>

[返回第一百四十章习题](140_bochner_identity_for_holomorphic_tensors.md#习题)

## 第一百四十一章

<div data-mb-solution="ch141-ex01-answer" data-mb-for="ch141-ex01">

**141.1** 同一 Kähler 类的体积积分固定，故若 $\omega_\varphi^n=C e^F\omega^n$，必须 $C\int_Xe^F\omega^n=\int_X\omega^n$，唯一可能的正数为这两个积分之比。由第 104 章的 Ricci 差公式，$\rho_{\omega_\varphi}=\rho_\omega-\mathcal D\log(\omega_\varphi^n/\omega^n)=\mathcal D F-\mathcal D(\log C+F)=0$。存在性仍需 Calabi–Yau 定理；这一步只是验证满足体积方程的解恰有目标 Ricci 曲率。

</div>

<div data-mb-solution="ch141-ex02-answer" data-mb-for="ch141-ex02">

**141.2** 把 $\Omega$ 改成 $a\Omega$ 后，$V_\Omega=i^{n^2}\Omega\wedge\bar\Omega$ 变成 $|a|^2V_\Omega$，积分亦乘因子 $|a|^2$。所以右端 $\frac{\int\omega^n}{\int V_\Omega}V_\Omega$ 不变。Calabi–Yau 存在性和第 104 章体积形式唯一性表明该同类解唯一（势只差常数），故 Ricci 平坦度量不变。

</div>

<div data-mb-solution="ch141-ex03-answer" data-mb-for="ch141-ex03">

**141.3** 由第 104 章使用的 Calabi–Yau 存在性定理及本章 (141.1)，实第一陈类为零时存在给定类中的 Ricci 平坦 Kähler 度量。因此典范丛有平坦 Chern 联络。单连通使所有闭路平行传输在典范线丛上为恒等：平坦联络的平行传输仅依闭路同伦类。固定非零典范纤维向量沿任意路径传输，得到处处非零的平行截面；因 Chern 联络的 $(0,1)$ 部分就是全纯结构，此截面全纯。所以 $K_X\simeq\mathcal O_X$。未使用完整 holonomy 分类定理，只用了 Ricci 平坦存在性及平坦联络性质。

</div>

<div data-mb-solution="ch141-ex04-answer" data-mb-for="ch141-ex04">

**141.4** 拉回覆盖到 $T$，全纯一形式为 $a\,dz+b\,dw$（第 126.2 节），而下降需要 $\sigma$-不变。因 $\sigma^*(dz)=dz$、$\sigma^*(dw)=-dw$，不变性迫使 $b=0$；$dz$ 本身确为不变非零截面且可下降，故空间恰为一维。对顶次形式，$\sigma^*\Omega_T=-\Omega_T$，全部全局全纯顶次形式是其倍数，所以没有非零不变者。但 $\Omega_T^{\otimes2}$ 的因子为 $(-1)^2=1$，它能下降为二次幂线丛的全纯非零框架。不能对商上的这一截面任意取全局全纯平方根：原典范线丛的 holonomy 正好是非平凡的符号字符。

</div>

<div data-mb-solution="ch141-ex05-answer" data-mb-for="ch141-ex05">

**141.5** 设仿射提升为 $z\mapsto U_Az+b_A$，其微分为 $U_A$，平移项的导数为零。故标准顶次形式 $\Omega=dz_1\wedge\cdots\wedge dz_n$ 被拉回为 $(\det U_A)\Omega$，且 $|\det U_A|=1$。自由有限群作用给全纯不分歧覆盖，商上的顶次形式对应原环面上的不变顶次形式。原环面顶次形式都是 $\Omega$ 的常数倍，因此商有非零全纯顶次形式当且仅当对每个 $A$ 都有 $\det U_A=1$。若成立，该标准形式下降且处处非零，给 $K_X$ 平凡；若失败，不存在非零全纯顶次形式，故 $K_X$ 不平凡。

</div>

[返回第一百四十一章习题](141_ricci_flat_metrics_canonical_holonomy_and_quotients.md#习题)

## 第一百四十二章

<div data-mb-solution="ch142-ex01-answer" data-mb-for="ch142-ex01">

**142.1** 令 $\sigma_j=dz_{2j-1}\wedge dz_{2j}$，每个 $\sigma_j^2=0$，不同二形式楔积交换，所以
$$
                      \sigma^m=m!\,\sigma_1\wedge\cdots\wedge\sigma_m
                                            =m!\,dz_1\wedge\cdots\wedge dz_{2m}.
$$
该顶次形式处处非零。若某个非零 $(1,0)$ 向量 $v$ 满足 $\iota_v\sigma=0$，则 $\iota_v\sigma^m=m(\iota_v\sigma)\wedge\sigma^{m-1}=0$，与非零顶次形式的收缩对非零向量非零矛盾。也可直接写 $\iota_v\sigma=\sum_j(v_{2j-1}dz_{2j}-v_{2j}dz_{2j-1})$，零条件强制每个分量均为零。

</div>

<div data-mb-solution="ch142-ex02-answer" data-mb-for="ch142-ex02">

**142.2** $\alpha$ 交错给 $g(Au,v)=\alpha(u,v)=-\alpha(v,u)=-g(u,Av)$，故 $A^*=-A$。因为 $\sigma$ 为 $(2,0)$ 型，$\alpha(Iu,v)=\alpha(u,Iv)$，故 $g(AIu,v)=g(Au,Iv)=-g(IAu,v)$，推出 $AI=-IA$。若 $\alpha(u,v)=0$ 对全部实向量 $v$ 成立，则也有 $\alpha(u,Iv)=0$，而 $\alpha(u,Iv)=-\beta(u,v)$，故 $\sigma(u,v)=0$。由复线性和 $\sigma$ 复非退化，实向量 $u$ 的 $(1,0)$ 部分为零，连同其共轭部分均为零，故实 $u=0$。因此 $\alpha$ 为实非退化形式。

</div>

<div data-mb-solution="ch142-ex03-answer" data-mb-for="ch142-ex03">

**142.3** $A^2=c^2 J_0^2=-c^2\operatorname{id}$，故正定平方根 $P=c\operatorname{id}$。新度量 $\widetilde g(u,v)=c\,g(u,v)$，$J=P^{-1}A=J_0$，$K=IJ_0=K_0$。所以在这个特殊情形归一化没有改变原四元数算子，仅将实度量乘常数 $c$，使相应 $\omega_J$、$\omega_K$ 也乘 $c$，和给定 $A$ 的尺度一致。若各方向尺度不一致，$P$ 就不必为常数倍恒等算子。

</div>

<div data-mb-solution="ch142-ex04-answer" data-mb-for="ch142-ex04">

**142.4** $K^2=IJIJ=-I^2J^2=-\operatorname{id}$。$JK=JIJ=-IJ^2=I$、$KI=IJI=-I^2J=J$；反向 $KJ=IJ^2=-I$，$IK=I^2J=-J$。结合已知 $JI=-IJ$，得任意两个不同的基本算子均反交换。

</div>

<div data-mb-solution="ch142-ex05-answer" data-mb-for="ch142-ex05">

**142.5** 由 $JI=-K,KI=J$ 得 $\sigma_I(Iu,v)=-g(Ku,v)+i g(Ju,v)=i\sigma_I(u,v)$，交错性给另一个槽位也复线性，故为 $(2,0)$ 型。三者平行，所以 $\omega_J,\omega_K$ 及 $\sigma_I$ 平行；其实部 $\omega_J$ 非退化，从而 $\sigma_I$ 在 $I$ 的复切丛上非退化，故 $\sigma_I^m$ 非零且平行。该顶次形式给典范线丛的平行非零框架，因此典范 Chern 联络曲率为零；在 Kähler 情形此曲率等于负 Ricci 曲率的相应形式。故原度量已经 Ricci 平坦，无需重新解体积方程。

</div>

[返回第一百四十二章习题](142_holomorphic_symplectic_forms_and_hyperkahler_metrics.md#习题)

## 第一百四十三章

<div data-mb-solution="ch143-ex01-answer" data-mb-for="ch143-ex01">

**143.1** 展开 $(a_1I+a_2J+a_3K)(b_1I+b_2J+b_3K)$，同指标的三项给 $-\sum_i a_ib_i$ 倍恒等。异指标成对组合给 $(a_2b_3-a_3b_2)I+(a_3b_1-a_1b_3)J+(a_1b_2-a_2b_1)K$，恰为 $L_{a\times b}$。若 $a\cdot b=0$，乘积即 $L_{a\times b}$，反向乘积为 $L_{b\times a}=-L_{a\times b}$；且单位垂直向量的叉积仍为单位向量，得到新的复结构。

</div>

<div data-mb-solution="ch143-ex02-answer" data-mb-for="ch143-ex02">

**143.2** $\zeta=1$ 时 $a=(0,1,0), b=(-2,0,2i)$，故 $\Sigma_1=-2\omega_I+2i\omega_K$，对应复结构 $J$。叉积 $b\times a=(-2i,0,-2)=ib$。$\zeta=i$ 时 $a=(0,0,1),b=(-2i,2,0)$，故 $\Sigma_i=-2i\omega_I+2\omega_J$，对应复结构 $K$，叉积 $b\times a=(2,2i,0)=ib$。两者均为相应复结构的全纯辛形式且与标准选基的形式只相差非零复常数。

</div>

<div data-mb-solution="ch143-ex03-answer" data-mb-for="ch143-ex03">

**143.3** 像坐标为 $[x:y:z]=[s^2:-2st:-t^2]$，满足 $y^2+4xz=0$。反向若 $x\ne0$，归一化为 $[1:y/x:z/x]$ 并取 $t/s=-y/(2x)$，由方程得到 $z/x=-(t/s)^2$。若 $x=0$，方程强制 $y=0$，只剩 $[0:0:1]$，由 $[s:t]=[0:1]$ 给出。该二次方程的梯度为 $(4z,2y,4x)$，只有在三个齐次坐标都为零时才同时消失，但这不是射影点，因此曲线光滑。$[0:0:1]$ 为 $\zeta=\infty$ 的周期线，即 $-I$ 的全纯辛形式 $\bar\sigma$ 的直线。

</div>

<div data-mb-solution="ch143-ex04-answer" data-mb-for="ch143-ex04">

**143.4** 实四维时 $m=1$，代 $a=(1,2,3)$，得 $\int_X(\omega_I+2\omega_J+3\omega_K)^2=2\operatorname{Vol}_g(X)(1+4+9)=28\operatorname{Vol}_g(X)$。对 $\Sigma_\zeta$，其系数向量 $b(\zeta)$ 满足 $b\cdot b=0$，故按 (143.7) 的复化版本 $\int_X\Sigma_\zeta\wedge\Sigma_\zeta=0$。这是各向同性周期条件，不意味着 $\Sigma_\zeta$ 自身为零。

</div>

<div data-mb-solution="ch143-ex05-answer" data-mb-for="ch143-ex05">

**143.5** 实八维时 $2m=4$。在 $(a_1\omega_I+a_2\omega_J+a_3\omega_K)^4$ 中，由二形式可交换楔积，$a_1^2a_2^2$ 的系数为 $\frac{4!}{2!2!}\omega_I^2\wedge\omega_J^2=6\,\omega_I^2\wedge\omega_J^2$。右侧 (143.7) 在同一单项式的系数是 $4!\operatorname{Vol}_g(X)\cdot2=48\operatorname{Vol}_g(X)$。比较并除以 $6$ 得
$$
                         \int_X\omega_I^2\wedge\omega_J^2
                                                =8\operatorname{Vol}_g(X).
$$

</div>

[返回第一百四十三章习题](143_hyperkahler_rotations_and_twistor_period_conic.md#习题)

## 第一百四十四章

<div data-mb-solution="ch144-ex01-answer" data-mb-for="ch144-ex01">

**144.1** 长正合列零次部分为 $H^0(\mathcal O(-d))\to H^0(\mathcal O)\to H^0(\mathcal O_{X_d})\to H^1(\mathcal O(-d))$，未带下标的层在 $\mathbb P^3$ 上。因为 $d>0$，第一项为零，第四项为零，第二项为 $\mathbb C$，故 $H^0(\mathcal O_{X_d})\simeq\mathbb C$。若 $X_d$ 多于一个连通分支，分支上取不同常数得到非常值全局全纯函数，矛盾，故连通。一次部分使 $H^1(\mathcal O_{X_d})$ 夹在 $H^1(\mathcal O)=0$ 和 $H^2(\mathcal O(-d))=0$ 之间，故为零。

</div>

<div data-mb-solution="ch144-ex02-answer" data-mb-for="ch144-ex02">

**144.2** 截断展开 $(1+H)^4=1+4H+6H^2$，$(1+dH)^{-1}=1-dH+d^2H^2$，相乘得 $1+(4-d)H+(d^2-4d+6)H^2$。顶陈数用 $\int_{X_d}H^2=d$ 得 $\chi_{\mathrm{top}}=d(d^2-4d+6)$。分别代入 $d=1,2,3,4$，得 $1\cdot3=3,\ 2\cdot2=4,\ 3\cdot3=9,\ 4\cdot6=24$。

</div>

<div data-mb-solution="ch144-ex03-answer" data-mb-for="ch144-ex03">

**144.3** 由伴随公式 $K_X\simeq\mathcal O_X$、结构层连通性给 $h^{2,0}=1$，由限制列 $h^{0,1}=0$。因 $X$ 紧 Kähler，Hodge 对称给 $h^{0,2}=1,h^{1,0}=0$，所以 $b_1=0$。Poincaré 对偶在紧定向实四维流形上给 $b_3=b_1=0,b_4=b_0=1$。由 Chern–Gauss–Bonnet 及 $c_2=6H^2$、$\int H^2=4$，Euler 示性数为 $24$，从而 $24=2+b_2$，$b_2=22$。最后 Hodge 二次分解给 $22=1+h^{1,1}+1$，即 $h^{1,1}=20$。无需以单连通性替代限制列求 $b_1$，也不是只从 Euler 数直接得出 Hodge 数。

</div>

<div data-mb-solution="ch144-ex04-answer" data-mb-for="ch144-ex04">

**144.4** 用全纯非零顶次形式收缩，$T^{1,0}X\simeq\Omega_X^1$，故 $H^{0,2}(X,T^{1,0}X)\simeq H^{1,2}(X)$。由 $b_3=0$ 和 Kähler Hodge 分解，后一空间为零。按第 134 章，每个高阶余量 $Q_m$ 都闭，而其上同调障碍位于这个零空间；故一阶闭方向总可逐阶延拓为形式解。真实解析变形还需要收敛性，例如第 136 章的 Sobolev 小解判据，或者典范平凡时第 137 章的收敛估计。

</div>

<div data-mb-solution="ch144-ex05-answer" data-mb-for="ch144-ex05">

**144.5** $K_{X_5}\simeq\mathcal O_{X_5}(1)$，扭转 (144.2) 得 $0\to\mathcal O(-4)\to\mathcal O(1)\to\mathcal O_{X_5}(1)\to0$。因为 $H^0(\mathcal O(-4))=H^1(\mathcal O(-4))=0$，全局截面由四个一次齐次坐标给出，故 $h^{2,0}=4$。同第一题，$H^1(\mathcal O_X)=0$、连通，Hodge 与 Poincaré 对偶给 $b_1=b_3=0,b_0=b_4=1$。Euler 数由 (144.4) 得 $5(25-20+6)=55$，故 $b_2=55-2=53$。Hodge 对称给 $h^{0,2}=4$，所以 $h^{1,1}=53-4-4=45$。

</div>

[返回第一百四十四章习题](144_quartic_k3_surfaces_chern_and_hodge_numbers.md#习题)

## 第一百四十五章

<div data-mb-solution="ch145-ex01-answer" data-mb-for="ch145-ex01">

**145.1** 因 $*e^{12}=e^{34},*e^{34}=e^{12}$，得到 $*\alpha=e^{34}-e^{12}=-\alpha$；$\alpha^2=-2e^{1234}=-2dV$。又 $*e^{13}=-e^{24},*e^{24}=-e^{13}$，所以 $*\beta=-e^{24}+e^{13}=\beta$。由于 $e^{13}\wedge e^{24}=-e^{1234}$，有 $\beta^2=-2e^{13}\wedge e^{24}=2dV$。两者的平方范数均为 $2$，符号分别符合反自对偶及自对偶。

</div>

<div data-mb-solution="ch145-ex02-answer" data-mb-for="ch145-ex02">

**145.2** 复维二的环面由 (126.1) 给 $h^{2,0}=1,h^{1,1}=4$，故按 (145.4) 总签名为 $(1+2\cdot1,4-1)=(3,3)$。其实 $(1,1)$ 部分只含 Kähler 类提供的一个正方向，其正交补原始空间维数 $3$ 且负定，故签名为 $(1,3)$。整体额外的两个正方向来自全纯二形式的实部和虚部，属于实 $(2,0)+(0,2)$ 部分，不属于实 $(1,1)$ 部分。

</div>

<div data-mb-solution="ch145-ex03-answer" data-mb-for="ch145-ex03">

**145.3** 令 $c=Q(D,H)/Q(H,H)$，$D_0=D-cH$，则 $Q(D_0,H)=0$，并且
$$
                       Q(D,D)=c^2Q(H,H)+Q(D_0,D_0)
                          \le\frac{Q(D,H)^2}{Q(H,H)}.
$$
乘正数 $Q(H,H)$ 得 (145.5)。等号成立只当 $Q(D_0,D_0)=0$；因正交补负定，等价于 $D_0=0$。给定数值有 $2^2=4\cdot1$，恰为等号，故 $D=(2/4)H=H/2$ 于实上同调。不意味着 $H/2$ 必为整数类；题目仅假定实 $(1,1)$ 类。

</div>

<div data-mb-solution="ch145-ex04-answer" data-mb-for="ch145-ex04">

**145.4** 第 144.5 题给光滑五次曲面 $h^{2,0}=4,h^{1,1}=45$。所以全实二次上同调签名为 $(1+2\cdot4,45-1)=(9,44)$，和为 $53=b_2$，相符。实 $(1,1)$ 部分签名为 $(1,44)$，另外八个正方向来自 $H^{2,0}\oplus H^{0,2}$ 的实部分。

</div>

<div data-mb-solution="ch145-ex05-answer" data-mb-for="ch145-ex05">

**145.5** 直线上 $Z_0=\lambda Z_1,Z_2=\mu Z_3$，所以 $\sum_j Z_j^4=(1+\lambda^4)Z_1^4+(1+\mu^4)Z_3^4=0$，因 $\lambda^4=\mu^4=-1$ 故位于 Fermat 曲面内。它是射影直线，度数为 $1$，故 $H\cdot C=1$；四次曲面 $H^2=4$。因典范丛平凡，伴随公式给 $\mathcal O(C)|_C\simeq K_C=K_{\mathbb P^1}$，度数为 $-2$，即 $C^2=-2$。展开
$$
                       (C-H/4)^2=-2-\tfrac12+\tfrac{4}{16}
                                         =-\tfrac94 .
$$
它与 $H$ 交为 $1-4/4=0$，故这是正极化正交补中的负向量，符合公式 (145.2)。

</div>

[返回第一百四十五章习题](145_hodge_index_and_surface_intersection_signatures.md#习题)

## 第一百四十六章

<div data-mb-solution="ch146-ex01-answer" data-mb-for="ch146-ex01">

**146.1** 按复双线性性，$Q(v,v)=Q(a,a)-Q(b,b)+2iQ(a,b)$，故 $Q(a,a)=Q(b,b)$、$Q(a,b)=0$。同时 $Q(v,\bar v)=Q(a,a)+Q(b,b)>0$，迫使两个平方都严格正。于是 $a,b$ 非零且互相正交，线性无关；其平面内 $Q(ra+sb,ra+sb)=(r^2+s^2)Q(a,a)>0$ 对非零 $(r,s)$ 成立。乘复数 $r+is\ne0$ 后实部和虚部分别为 $ra-sb,sa+rb$，变换行列式为 $r^2+s^2>0$，所以定向保持。

</div>

<div data-mb-solution="ch146-ex02-answer" data-mb-for="ch146-ex02">

**146.2** 对锥面的方程 $Q(v,v)=0$ 求导，得到 $2Q(v,\dot v)=0$，故允许的一阶向量是 $v^\perp$。因 $v\ne0$ 且 $Q$ 非退化，$Q(v,\cdot)$ 不为零泛函，确有一个独立复线性条件，所以 $v^\perp$ 复维 $21$。射影化再模去沿 $v$ 的缩放方向（它已在 $v^\perp$ 内），得到 $\operatorname{Hom}(\ell,\ell^\perp/\ell)$，复维 $21-1=20$。正性是不等式开条件，不引入新的切空间方程。

</div>

<div data-mb-solution="ch146-ex03-answer" data-mb-for="ch146-ex03">

**146.3** 记 $q=Q(w,w)$。因 $w\perp\Omega,\bar\Omega$，且 $Q(\Omega,\bar\Omega)=1$，计算
$$
                       Q(v(w),v(w))=q-2(q/2)=0.
$$
共轭为 $\bar v=\bar\Omega+\bar w-\tfrac12\bar q\Omega$，故
$$
                     Q(v(w),\bar v(w))=1+Q(w,\bar w)+\tfrac14|q|^2.
$$
当 $w=0$ 此值为 $1$，连续性保证所有充分小的 $w$ 上仍严格正，故代表给有效周期域点。

</div>

<div data-mb-solution="ch146-ex04-answer" data-mb-for="ch146-ex04">

**146.4** 原点处 $h$ 属于 $(1,1)$ 型，因而 $Q(h,\Omega)=Q(h,\bar\Omega)=0$。所以代 (146.6)，$Q(h,v(w))=Q(h,w)$，型别保持正好是该式为零。若 $w=ch$，则 $Q(h,w)=4c$，必须 $c=0$。这也直接说明该线性方程不是零方程，约束使局部复维降低一。

</div>

<div data-mb-solution="ch146-ex05-answer" data-mb-for="ch146-ex05">

**146.5** 第 139 章给周期微分将 $H^{0,1}(X,T^{1,0}X)$ 经体积收缩同构送到 $H^{1,1}(X)$（在周期线的射影切空间中按 $v$ 的取值识别）。由 (146.3) 和 (146.4)，这正是 $\mathcal D$ 在该点的整个切空间。局部实际变形族的参数切空间与前者同构且维数为 $20$，所以周期映射的微分可逆；全纯反函数定理推出它把原点附近的某邻域双全纯映到期域的一开邻域。这只使用原点微分及局部域，不能证明相隔很远的不同参数不产生相同周期，也不能证明任意遥远周期点均落在某个全局族中。因此与全局 Torelli、全局周期满射是不同层次的结论。

</div>

[返回第一百四十六章习题](146_k3_period_domain_and_polarized_local_deformation.md#习题)

## 第一百四十七章

<div data-mb-solution="ch147-ex01-answer" data-mb-for="ch147-ex01">

**147.1** 链级映射 $\xi\mapsto\xi^{0,k}$ 与微分相容，因为 $(d\xi)^{0,k+1}=\bar\partial\xi^{0,k}$；在次数零上确实扩展常数函数的包含 $\mathbb C\subset\mathcal O_X$，所以通过 de Rham 与 Dolbeault 解消相应层给出的上同调映射，就是取复 de Rham 类后投影到 $H^{0,2}_{\bar\partial}$。紧 Kähler Hodge 分解将这一投影识别为 $(0,2)$ 分量。若类来自整数上同调，它的复像满足共轭实性，故 $(2,0)$ 分量为 $(0,2)$ 的共轭；一个消失就使另一个也消失，从而只剩 $(1,1)$。但任意复值上同调类未必满足共轭实性，单独 $(0,2)$ 分量为零不足以推出纯 $(1,1)$ 型。

</div>

<div data-mb-solution="ch147-ex02-answer" data-mb-for="ch147-ex02">

**147.2** $c$ 的实代表为 Kähler 形式 $\omega$，由 (147.2) 存在全纯线丛 $L$ 使 $c_1(L)=c$。取初始光滑度量 $h$，则差 $\omega-iF_h/(2\pi)$ 闭、实、型别 $(1,1)$，且为 $d$ 恰当。由 $dd^c$ 引理写成 $\frac i{2\pi}\partial\bar\partial\phi$，$\phi$ 实。因为 Chern 曲率局部为 $-\partial\bar\partial\log h$，令 $h'=e^{-\phi}h$ 后 $F_{h'}=F_h+\partial\bar\partial\phi$，故 $iF_{h'}/(2\pi)=\omega$。这里必须使用负号 $e^{-\phi}$，否则曲率沿相反方向变化。

</div>

<div data-mb-solution="ch147-ex03-answer" data-mb-for="ch147-ex03">

**147.3** $\delta_\perp=\delta-\frac{2}{4}h=\delta-h/2$，平方为 $\delta^2-(h\cdot\delta)^2/h^2=0-4/4=-1<0$。所以 $\delta_\perp\ne0$，$\delta$ 并非与 $h$ 成比例。在固定极化的周期域中，$\delta$ 的额外型别条件等于 $Q(\delta_\perp,v)=0$。因 $\delta_\perp$ 为负平方的实 $(1,1)$ 向量，不可能与各向同性周期 $v$ 成复比例，它在期域切空间上的线性泛函非零（否则由非退化性推出这种比例）。故在当前点是一个真正的复余维一条件，而非原极化条件的重复。

</div>

<div data-mb-solution="ch147-ex04-answer" data-mb-for="ch147-ex04">

**147.4** 假设非零 $\delta$ 的条件包含一个开邻域。在其中任一点 $\ell=\mathbb Cv$，由 $Q(\delta,v)=0$ 且线性函数沿全部切方向微分为零，得 $Q(\delta,w)=0$ 对 $w\in v^\perp$ 成立；因为切向量由 $v^\perp/\mathbb Cv$ 表示，而对 $v$ 本身亦为零。$Q$ 非退化使 $(v^\perp)^\perp=\mathbb Cv$，故 $\delta$ 为 $v$ 的复倍数。但开邻域含另一不同周期线，重复即迫使 $\delta$ 同时在两个不同直线中，即为零，矛盾。整数格非零元素可数，每一个条件是相对闭且无内点的集合，补集是开稠密的；局部周期域是有限维流形，从而 Baire 定理给可数个这样的开稠密集之交仍稠密。

</div>

<div data-mb-solution="ch147-ex05-answer" data-mb-for="ch147-ex05">

**147.5** 实像 Picard 秩为 $1$ 且包含非零整数向量 $h$，故其整数 Hodge 格的有理张成空间为 $\mathbb Qh$。原始向量的定义等价于它在某个整数格基中的各坐标最大公约数为 $1$。若整数格向量 $\delta=rh$，$r\in\mathbb Q$，则选整数 $c_j$ 使 $\sum_j c_jh_j=1$（Bézout 恒等式），有 $r=\sum_jc_j\delta_j\in\mathbb Z$，故 $\delta$ 是 $h$ 的整数倍。若 $h$ 不原始，例如 $h=2h_0$ 且 $h_0$ 原始，则 $h_0$ 亦为整数 $(1,1)$ 类，且非 $h$ 的整数倍；所以此时只能保证是相同有理直线内的整数点，不能推出以 $h$ 自身为格生成元。

</div>

[返回第一百四十七章习题](147_integral_hodge_classes_and_noether_lefschetz_loci.md#习题)

## 第一百四十八章

<div data-mb-solution="ch148-ex01-answer" data-mb-for="ch148-ex01">

**148.1** 若 $dr$ 与 $dr\circ J$ 线性相关，由 $dr\ne0$ 可写 $dr\circ J=c\,dr$，$c$ 为实数。再右复合 $J$，左侧为 $-dr$、右侧为 $c^2dr$，即 $c^2=-1$，矛盾。因此两者独立，其公共核 $H_p$ 在实维 $2n$ 环境空间内余维 $2$，即实维 $2n-2$。它 $J$ 不变，其复化分解为 $+i,-i$ 特征空间且二者共轭、同维，故 $(1,0)$ 部分的复维为 $n-1$。也可直接由 (148.1) 的一个非零复线性约束得到这一维数。

</div>

<div data-mb-solution="ch148-ex02-answer" data-mb-for="ch148-ex02">

**148.2** 在 $M$ 上 $\theta'=e^\phi\theta$，故 $d\theta'=e^\phi(d\phi\wedge\theta+d\theta)$。对复切方向 $\theta=0$，因此 $\mathcal L_{\theta'}=e^\phi\mathcal L_\theta$，乘严格正常数（每点而言）不改变惯性指标及严格正性。若 $\theta$ 接触，尝试 $T'=e^{-\phi}T$，确有 $\theta'(T')=1$，但对 $U\in H$，
$$
                    d\theta'(T',U)
                     =d\phi(T)\theta(U)-d\phi(U)\theta(T)+d\theta(T,U)
                     =-d\phi(U).
$$
若 $d\phi|_H\ne0$，这个场不满足 Reeb 条件；必须再加由 $d\theta|_H$ 非退化决定的水平修正，所以一般并非仅缩放原场。

</div>

<div data-mb-solution="ch148-ex03-answer" data-mb-for="ch148-ex03">

**148.3** 在原点 $\partial r$ 只有 $z_3$ 的分量非零，故 $T^{1,0}_0M=\operatorname{span}_{\mathbb C}(\partial_{z_1},\partial_{z_2})$。复 Hessian 在这一空间的矩阵为 $\operatorname{diag}(1,-1)$，签名 $(1,1)$，一正一负而非退化。所以 $\theta$ 满足接触条件，但 Levi 不严格正，也不是严格拟凸的正侧例子。接触性只需要非退化，不要求正定性。

</div>

<div data-mb-solution="ch148-ex04-answer" data-mb-for="ch148-ex04">

**148.4** 场 $T(z)=iz$ 的常微分方程 $\dot z=iz$ 给流 $\varphi_t(z)=e^{it}z$，保持球面。计算 $\theta(T)=\sum_j|z_j|^2=1$，而对球面切向量 $V$，$d\theta(T,V)=-2\operatorname{Re}\sum_j\bar z_j V^j=0$，故确为 Reeb 流。若 $\varphi_t(z)=z$，因为球面点至少一分量非零，必 $e^{it}=1$。最小正周期因此为 $2\pi$，对每一点相同。

</div>

<div data-mb-solution="ch148-ex05-answer" data-mb-for="ch148-ex05">

**148.5** Levi 非退化意味着 $d\theta|_H$ 为实非退化交错形式。在任一点取非零 $u\in H_p$，存在 $v\in H_p$ 使 $d\theta(u,v)\ne0$（$n\ge2$ 保证 $H_p$ 非零）。通过局部光滑框架将 $u,v$ 延拓为 $H$ 的局部实截面 $U,V$，由 $\theta(U)=\theta(V)=0$ 得 $\theta([U,V])=-d\theta(U,V)$，因而在 $p$ 非零，证明括号在 $TM/H$ 中的投影非零。平坦超平面的 $d\theta=0$，同一恒等式给任何水平括号的横向分量均为零，所以不可能找到这样的场。

</div>

[返回第一百四十八章习题](148_cr_hypersurfaces_levi_and_contact_geometry.md#习题)

## 第一百四十九章

<div data-mb-solution="ch149-ex01-answer" data-mb-for="ch149-ex01">

**149.1** $w=t+i\sum_j z_j\bar z_j$，代 $L_j=\partial_{z_j}+i\bar z_j\partial_t$ 得 $L_jw=i\bar z_j+i\bar z_j=2i\bar z_j$，$L_j\bar w=-i\bar z_j+i\bar z_j=0$，而 $L_j z_k=\delta_{jk},L_j\bar z_k=0$，故它对应环境的切向 $(1,0)$ 向量场 $\partial_{z_j}+2i\bar z_j\partial_w$。括号中唯一可能非零的分量来自 $t$ 系数的微分：
$$
        [L_j,\bar L_k]=\big(\partial_{z_j}(-iz_k)
                                 -\partial_{\bar z_k}(i\bar z_j)\big)\partial_t
                                  =-2i\delta_{jk}\partial_t .
$$
因为系数均与 $t$ 无关，不产生其他项。

</div>

<div data-mb-solution="ch149-ex02-answer" data-mb-for="ch149-ex02">

**149.2** 对 $(z,t)$ 左乘，取第二因子实方向 $(\epsilon,0)$ 得横向位移 $2\epsilon\operatorname{Im}z=2\epsilon y$，产生 $X=\partial_x+2y\partial_t$。取 $(i\epsilon,0)$，其共轭为 $-i\epsilon$，额外位移 $2\epsilon\operatorname{Im}(-iz)=-2\epsilon x$，得 $Y=\partial_y-2x\partial_t$。计算 $[X,Y]=(\partial_x(-2x)-\partial_y(2y))\partial_t=-4\partial_t$。而 (149.2) 展开为 $\theta=\tfrac12dt+xdy-ydx$，所以 $\theta(X)=y-y=0$、$\theta(Y)=-x+x=0$，确为水平场。

</div>

<div data-mb-solution="ch149-ex03-answer" data-mb-for="ch149-ex03">

**149.3** 极坐标积分，令 $u=2\lambda r^2$，得到
$$
              \|g\|^2=2\pi\int_0^\infty r^{2k+1}e^{-2\lambda r^2}dr
                                  =\frac{\pi k!}{(2\lambda)^{k+1}}.
$$
这些 $e^{-\lambda|z|^2}z^k$ 在无权空间的角向积分正交，对应 Fock 空间的完整单项式基。按范数倒数求和，
$$
             P_\lambda(z,w)=e^{-\lambda(|z|^2+|w|^2)}
                         \sum_{k\ge0}\frac{(2\lambda)^{k+1}}{\pi k!}
                                                     z^k\bar w^k
                  =\frac{2\lambda}{\pi}
                           e^{-\lambda(|z|^2+|w|^2)+2\lambda z\bar w}.
$$
与 (149.8) 的一维情形一致。

</div>

<div data-mb-solution="ch149-ex04-answer" data-mb-for="ch149-ex04">

**149.4** 令 $h=e^{\lambda|z|^2}g$，方程给 $\partial_{\bar z_j}h=0$，故 $h$ 整。若 $\lambda<0$，有 $e^{-2\lambda|z|^2}\ge1$，由 $\|g\|^2=\int|h|^2e^{-2\lambda|z|^2}<\infty$ 知 $\int|h|^2<\infty$。对任意 $z_0$，$|h(z_0)|^2$ 不超过任意半径球中 $|h|^2$ 平均值，后者被常数除以球体积控制，半径趋于无穷使其为零，故 $h=g=0$。反之 $\lambda>0$ 时例如 $h=1$ 给非零的 $g=e^{-\lambda|z|^2}$，平方可积，且全体单项式给无限维解空间。

</div>

<div data-mb-solution="ch149-ex05-answer" data-mb-for="ch149-ex05">

**149.5** 代 $m=1,z=w=0$，式 (149.9) 化为
$$
                      S_\epsilon((0,t),(0,s))
                                  =\frac1{\pi^2(\epsilon-i(t-s))^2}.
$$
当 $t=s$，此值为 $1/(\pi^2\epsilon^2)$，趋于正无穷，因此 $\epsilon\downarrow0$ 时对角线上不可能定义有限的点态核值。这并不否定算子极限的存在；由正频率衰减乘子和 Plancherel，可在 $L^2$ 中得到强算子收敛，核则以相应分布意义理解。

</div>

[返回第一百四十九章习题](149_heisenberg_cr_model_and_fourier_fock_modes.md#习题)

## 第一百五十章

<div data-mb-solution="ch150-ex01-answer" data-mb-for="ch150-ex01">

**150.1** 设两个普通光滑扩张 $U,U'$ 在所有反全纯切场上评价相同，记 $W=U-U'$。对任意 $q+1$ 个反全纯切场，外微分交错公式中的求导项都是对沿 $M$ 恒为零的函数作切向微分，所以为零；括号项由反全纯切分布在括号下闭合，也都是对 $W$ 的零评价。因此 $dU$ 与 $dU'$ 的切向限制相同，$\bar\partial_b$ 良定义。对 $u$ 选择扩张 $U$，则 $\bar\partial_bu$ 的扩张可选 $dU$，再求一次限制即 $d^2U$ 的限制为零，得到 $\bar\partial_b^2=0$。

</div>

<div data-mb-solution="ch150-ex02-answer" data-mb-for="ch150-ex02">

**150.2** 由楔积顺序与 (150.2)，
$$
       \bar\partial_b u=(\bar L_1u_2-\bar L_2u_1)
                                                 d\bar z_1\wedge d\bar z_2 .
$$
收缩给 $\iota_1(d\bar z_1\wedge d\bar z_2)=d\bar z_2$、$\iota_2(d\bar z_1\wedge d\bar z_2)=-d\bar z_1$。由 (150.4)，
$$
               \bar\partial_b^*(v\,d\bar z_1\wedge d\bar z_2)
                                  =(L_2v)d\bar z_1-(L_1v)d\bar z_2.
$$

</div>

<div data-mb-solution="ch150-ex03-answer" data-mb-for="ch150-ex03">

**150.3** 横向系数为 $i(m-2q)\partial_t$。当 $m=3$，$q=0,1,2,3$ 时分别为 $3i\partial_t,\ i\partial_t,\ -i\partial_t,\ -3i\partial_t$。其正负改变反映次数效应；同一水平二阶项在所有这些次数相同。

</div>

<div data-mb-solution="ch150-ex04-answer" data-mb-for="ch150-ex04">

**150.4** $\partial_z$ 与 $\partial_{\bar z}$ 交换，乘 $z,\bar z$ 的算子也交换。只剩 $[\partial_{\bar z},\lambda\bar z]=\lambda I$、$[\lambda z,-\partial_z]=\lambda I$，故 $[A,A^*]=2\lambda I$。因此 $A^*A=AA^*-2\lambda I$，若 $\lambda<0$，对紧支撑光滑 $v$ 取内积得到
$$
                 \langle A^*Av,v\rangle=\|A^*v\|^2+2|\lambda|\|v\|^2
                                      \ge2|\lambda|\|v\|^2 .
$$
这也表示相应非负闭二次型延拓的下界。

</div>

<div data-mb-solution="ch150-ex05-answer" data-mb-for="ch150-ex05">

**150.5** $m=4,q=2$ 时，正频率有下界 $2\lambda q=4\lambda$，负频率有下界 $2|\lambda|(m-q)=4|\lambda|$，故全部频率统一下界为 $4|\lambda|$。若 $q=0$，正频率的下界改为零，且 $g=e^{-\lambda|z|^2}$ 的确为非零零能量解；负频率下界仍为 $8|\lambda|$。所以端点次数不能获得跨两个半频轴的同一严格正下界。

</div>

[返回第一百五十章习题](150_tangential_dolbeault_and_kohn_laplacian.md#习题)

## 第一百五十一章

<div data-mb-solution="ch151-ex01-answer" data-mb-for="ch151-ex01">

**151.1** 此时 $c=\min(1,5-1)=1$，所以 (151.2) 下界为 $2|\lambda|$，(151.3) 为 $2\||D_t|^{1/2}u\|^2\le Q_b(u)$。又 $|m-2q|=3$，代 (151.5) 得系数 $4+2\cdot3/1=10$，即 $\mathcal H(u)\le10Q_b(u)$。

</div>

<div data-mb-solution="ch151-ex02-answer" data-mb-for="ch151-ex02">

**151.2** 令 $a=L_ju,b=\bar L_ju$，则 $X_ju=a+b$、$Y_ju=i(a-b)$，故
$$
                      \|X_ju\|^2+\|Y_ju\|^2
                          =\|a+b\|^2+\|a-b\|^2=2\|a\|^2+2\|b\|^2.
$$
当 $m=2q$，(150.6) 给 $\Box_{b,q}=-\tfrac14\sum_j(X_j^2+Y_j^2)$。这些实场关于选定 Lebesgue 体积的散度为零（$t$ 分量系数独立于 $t$），故分部积分得 $Q_b(u)=\tfrac14\mathcal H(u)$。这和 (151.4) 的横向项恰好为零一致。

</div>

<div data-mb-solution="ch151-ex03-answer" data-mb-for="ch151-ex03">

**151.3** 频率 $\lambda$ 上，实坐标梯度可以写成水平算子向量减乘法向量 $2i\lambda(y_1,\ldots,y_m,-x_1,\ldots,-x_m)v$。其第二项的 $L^2$ 范数为 $2|\lambda|\||z|v\|_z\le2|\lambda|R_0\|v\|_z$；第一项的向量范数即 $E_{\mathrm{hor}}(v)^{1/2}$。用三角不等式得到 (151.6)。若 $\widehat v(\xi)=\int e^{-i\xi\cdot z}v(z)\,dV(z)$（把 $z$ 视为实坐标），则
$$
 \int|\xi|\,|\widehat v|^2\frac{d\xi}{(2\pi)^{2m}}
 \le \left(\int|\xi|^2|\widehat v|^2\frac{d\xi}{(2\pi)^{2m}}\right)^{1/2}
      \left(\int|\widehat v|^2\frac{d\xi}{(2\pi)^{2m}}\right)^{1/2}
 =\|\nabla_z v\|_z\|v\|_z .
$$
其中最后等号为 Plancherel，因而与所取变换规范一致。

</div>

<div data-mb-solution="ch151-ex04-answer" data-mb-for="ch151-ex04">

**151.4** 平方范数在 $z$ 积分为 $N^m\int|\chi(z)|^2e^{-2N|z|^2}dV(z)$；代 $v=\sqrt N z$，实维 $2m$ 使 Jacobian 为 $N^{-m}$，所以极限是 $\int_{\mathbb C^m}e^{-2|v|^2}dV(v)=(\pi/2)^m$。另乘 $t$ 因子的平方范数 $\|\psi\|^2$ 给所求极限。带 $z_j$ 的平方范数则额外出现 $|v_j|^2/N$，因此
$$
        \|z_j u_N\|^2= \frac{\|\psi\|^2}{N}
                     \int |v_j|^2|\chi(v/\sqrt N)|^2e^{-2|v|^2}dV(v)
                                      =O(N^{-1}).
$$
$L_j$ 的主项是 $-2N\bar z_j u_N$，其平方范数为 $4N^2\|z_j u_N\|^2=O(N)$，故能量阶数如所断言。

</div>

<div data-mb-solution="ch151-ex05-answer" data-mb-for="ch151-ex05">

**151.5** 对 Gaussian 因子 $\partial_{\bar z_j}e^{-N|z|^2}=-Nz_j e^{-N|z|^2}$，而 $-iz_j\partial_t e^{iNt}=Nz_j e^{iNt}$，主项相消。剩余 $\partial_{\bar z_j}\chi$ 项的平方积分为指数小量（其支撑与零点距正），另一个含 $z_j\psi'$ 的项由上一题变量代换给 $O(N^{-1})$。所以在 $q=0$，$Q_b(u_N)=\sum_j\|\bar L_j u_N\|^2=O(N^{-1})$，且 $\|u_N\|^2$ 有界。横向 Fourier 变换把 $\widehat\psi(\lambda)$ 平移到 $\widehat\psi(\lambda-N)$，在 $|\lambda-N|\le R$ 有固定正质量，$z$ 因子范数趋于正数；在此区间 $|\lambda|\ge N/2$ 对充分大 $N$ 成立，从而 $\|u_N\|_{H^\gamma}^2\ge c_\gamma N^{2\gamma}$。若 $\gamma>0$ 的能量估计成立，右端保持有界而左端趋于无穷，矛盾。

</div>

[返回第一百五十一章习题](151_heisenberg_model_subelliptic_half_derivative.md#习题)

## 第一百五十二章

<div data-mb-solution="ch152-ex01-answer" data-mb-for="ch152-ex01">

**152.1** 写 $w=t+i(|z|^2+r)$，因为 $F$ 全纯，其反全纯环境变量导数均为零。链式法则得 $\partial_{\bar z_j}F_r=i z_j F_w$，$\partial_tF_r=F_w$、$\partial_rF_r=iF_w$。因此 $(\partial_{\bar z_j}-iz_j\partial_t)F_r=0$，且 $\partial_r F_r=i\partial_t F_r$。对 $t$ Fourier 后 $\partial_t$ 变成 $i\lambda$，所以第一式成为 $(\partial_{\bar z_j}+\lambda z_j)\widehat F_r=0$，第二式成为 $\partial_r\widehat F_r=-\lambda\widehat F_r$。

</div>

<div data-mb-solution="ch152-ex02-answer" data-mb-for="ch152-ex02">

**152.2** Fock 核满足评价公式 $h_\lambda(z)=\langle h_\lambda,K_\lambda(\cdot,z)\rangle$，范数恒等式 $\|K_\lambda(\cdot,z)\|^2=K_\lambda(z,z)$。由 Cauchy–Schwarz，
$$
              |h_\lambda(z)|\le\|g_\lambda\|_z\,
                                (2\lambda/\pi)^{m/2}e^{\lambda|z|^2}.
$$
若紧集的最小正高度为 $r_0$，则 $|e^{i\lambda w}h_\lambda(z)|\le(2/\pi)^{m/2}\lambda^{m/2}e^{-\lambda r_0}\|g_\lambda\|_z$。在 $\lambda$ 上作 Cauchy–Schwarz，可积上界为常数乘 $(\int_0^\infty\lambda^m e^{-2\lambda r_0}d\lambda)^{1/2}(\int_0^\infty\|g_\lambda\|_z^2d\lambda)^{1/2}$，有限，支配函数与紧集内的点无关。因此积分一致绝对收敛。

</div>

<div data-mb-solution="ch152-ex03-answer" data-mb-for="ch152-ex03">

**152.3** 对 $\lambda\in[\lambda_0,\lambda_1]$、$r>0$，有 $e^{-2r\lambda_1}\le e^{-2r\lambda}\le e^{-2r\lambda_0}$。由 (152.8) 积分得 $e^{-2r\lambda_1}\|f\|^2\le\|F_r\|^2\le e^{-2r\lambda_0}\|f\|^2$，取平方根给 $e^{-r\lambda_1}\|f\|\le\|F_r\|\le e^{-r\lambda_0}\|f\|$。这反映支撑远离零频率的数据向内延拓时有统一指数衰减。

</div>

<div data-mb-solution="ch152-ex04-answer" data-mb-for="ch152-ex04">

**152.4** 反向描述 (152.9) 给存在正频数据 $g_\lambda$，各切片变换为 $e^{-r\lambda}g_\lambda$。由 Hardy 上界和单调收敛，$g$ 在 $\lambda,z$ 中平方可积，其逆 Fourier 变换为强 $L^2$ 边界值。若该值为零，Plancherel 迫使 $g=0$ 几乎处处，故每个 $F_r=0$ 于 $L^2$，又切片函数连续，于各切片处处为零。因此任一点的高度均为正，可知 $F\equiv0$。

</div>

<div data-mb-solution="ch152-ex05-answer" data-mb-for="ch152-ex05">

**152.5** 此处 $h_\lambda(z)=\boldsymbol1_{[1,2]}(\lambda)$，对 $\lambda\in[1,2]$，
$$
                        \|g_\lambda\|_z^2=\int_{\mathbb C}e^{-2\lambda|z|^2}\,dV
                                                  =\frac{\pi}{2\lambda}.
$$
故边界平方范数为 $\frac1{2\pi}\int_1^2\frac{\pi}{2\lambda}d\lambda=(\log2)/4$。在 $z=0,w=ir$，延拓公式给 $F(0,ir)=\frac1{2\pi}\int_1^2 e^{-\lambda r}d\lambda=(e^{-r}-e^{-2r})/(2\pi r)$，其中 $r>0$。

</div>

[返回第一百五十二章习题](152_siegel_hardy_boundary_and_holomorphic_extension.md#习题)

## 第一百五十三章

<div data-mb-solution="ch153-ex01-answer" data-mb-for="ch153-ex01">

**153.1** 对每个固定 $z$，$w=t+i(|z|^2+r)$，从 $(t,r)$ 到 $(\operatorname{Re}w,\operatorname{Im}w)$ 的 Jacobian 为 $1$；连同原 $z$ 坐标，整体变换矩阵是块三角、对角块均为恒等，所以总体 Jacobian 为 $1$。由此
$\|F\|_\alpha^2=\int_0^\infty r^\alpha\int |F_r(z,t)|^2dV(z)\,dt\,dr$，
即 (153.2)。在 $W_\alpha$ 中令 $v=2\lambda r$，得 $\Gamma(\alpha+1)/(2\lambda)^{\alpha+1}$。分别取 $\alpha=0,1,2$，$\Gamma(1)=1,\Gamma(2)=1,\Gamma(3)=2$，故 $W_0=1/(2\lambda),W_1=1/(4\lambda^2),W_2=1/(4\lambda^3)$。

</div>

<div data-mb-solution="ch153-ex02-answer" data-mb-for="ch153-ex02">

**153.2** 写 $w=t+i(|z|^2+r(P))$、$\eta=s+i(|\zeta|^2+r(Q))$。$-i(\eta-\bar w)$ 的实部是 $|\zeta|^2+|z|^2+r(P)+r(Q)$；减去 $2\operatorname{Re}(\zeta\cdot\bar z)$ 后得到 $|\zeta-z|^2+r(P)+r(Q)>0$。当 $Q=P$ 时，虚部也为零，直接代入得 $B(P,P)=2r(P)$。

</div>

<div data-mb-solution="ch153-ex03-answer" data-mb-for="ch153-ex03">

**153.3** 此时 $m+\alpha+2=5$，$\Gamma(5)=24,\Gamma(2)=1$，常数为 $2^{2+1}\cdot24/\pi^3=192/\pi^3$。所以核为 $K_1(Q,P)=\frac{192}{\pi^3}B(Q,P)^{-5}$；对角值 $\frac{192}{\pi^3}(2r(P))^{-5}=\frac6{\pi^3}r(P)^{-5}$。这也与 (153.8) 的 $\Gamma(5)/(4\pi^3\Gamma(2))=6/\pi^3$ 相符。

</div>

<div data-mb-solution="ch153-ex04-answer" data-mb-for="ch153-ex04">

**153.4** 令 $\delta_s(z,w)=(sz,s^2w)$，$s>0$。它是域的双全纯自同构，$r(\delta_sP)=s^2r(P)$，Euclidean 实 Jacobian 为 $s^{2m}s^4=s^{2m+4}$。故加权测度缩放为 $s^{2m+4+2\alpha}$；令 $p=m+2+\alpha$，则映射 $U_sF(P)=s^pF(\delta_sP)$ 是 $A^2_\alpha$ 的酉同构（直接换变量验证，逆为 $U_{1/s}$）。按点评价极值 $K_\alpha(P,P)=\sup_{\|G\|_\alpha=1}|G(P)|^2$，取 $G=U_sF$ 遍历单位球，得到 $K_\alpha(P,P)=s^{2p}K_\alpha(\delta_sP,\delta_sP)$，即 $K_\alpha(\delta_sP,\delta_sP)=s^{-2m-4-2\alpha}K_\alpha(P,P)$，与 (153.8) 完全一致。

</div>

<div data-mb-solution="ch153-ex05-answer" data-mb-for="ch153-ex05">

**153.5** 同上章数据，$\|g_\lambda\|_z^2=\pi/(2\lambda)$ 对 $1\le\lambda\le2$，其余为零。$\alpha=0$ 时由 (153.3) 得
$$
                       \|F\|_0^2=\frac1{2\pi}\int_1^2
                                         \frac1{2\lambda}\frac{\pi}{2\lambda}
                                                          \,d\lambda
                                   =\frac18(1-\tfrac12)=\frac1{16}.
$$
前一章该函数的 Hardy 平方范数为 $(\log2)/4$，这两个范数不同，因为 Bergman 频率测度额外乘 $(2\lambda)^{-1}$。在这个数据支持区间该权重小于等于 $1/2$，故 Bergman 平方范数小于 Hardy 平方范数；不能据此推断所有 Hardy 函数的 Bergman 范数均较小，因为小正频率处该权重可以任意大。

</div>

[返回第一百五十三章习题](153_weighted_siegel_bergman_kernel_via_fock_transform.md#习题)

## 第一百五十四章

<div data-mb-solution="ch154-ex01-answer" data-mb-for="ch154-ex01">

**154.1** 极坐标给 $\|z^k\|^2=2\pi\int_0^1r^{2k+1}(1-r^2)\,dr$，令 $t=r^2$ 得 $\pi\int_0^1t^k(1-t)\,dt=\pi((k+1)^{-1}-(k+2)^{-1})=\pi/((k+1)(k+2))$。所以 $K(z,w)=\pi^{-1}\sum_{k\ge0}(k+1)(k+2)(z\bar w)^k=2/(\pi(1-z\bar w)^3)$，与 $p=3,c_\alpha=\Gamma(3)/(\pi\Gamma(2))=2/\pi$ 一致。

</div>

<div data-mb-solution="ch154-ex02-answer" data-mb-for="ch154-ex02">

**154.2** $n=2,\alpha=2$ 给 $p=5$，总加权体积是常数函数 $1$ 的范数平方，(154.1) 在 $\nu=0$ 给 $\pi^2\Gamma(3)/\Gamma(5)=2\pi^2/24=\pi^2/12$。核常数 $c_\alpha=\Gamma(5)/(\pi^2\Gamma(3))=12/\pi^2$，与总体积互为倒数。对角核为 $(12/\pi^2)\delta(a)^{-5}$。

</div>

<div data-mb-solution="ch154-ex03-answer" data-mb-for="ch154-ex03">

**154.3** 在标准位置，第一分量 $v_1=(r_a-u_1)/(1-r_a u_1)$，求导得 $\partial v_1/\partial u_1=-(1-r_a^2)/(1-r_a u_1)^2$，其它变量的导数为零。其余分量 $v_j=-\sqrt{1-r_a^2}u_j/(1-r_a u_1)$，对相应 $u_j$ 的导数为 $-\sqrt{1-r_a^2}/(1-r_a u_1)$，对其它 $u_k$（$k\notin\{1,j\}$）为零。故微分为下三角，行列式模平方为 $(1-r_a^2)^{n+1}/|1-r_a u_1|^{2n+2}$。再乘 $\delta(v)^\alpha=(\delta(a)\delta(u)/|1-\langle u,a\rangle|^2)^\alpha$，并把 $\delta(u)^\alpha dV(u)$ 记为 $dV_\alpha(u)$，得到 (154.5)。

</div>

<div data-mb-solution="ch154-ex04-answer" data-mb-for="ch154-ex04">

**154.4** 写 $z=\Phi_a(u)$，$|u|<r$。由 $1-\langle\Phi_a(u),a\rangle=\delta(a)/(1-\langle u,a\rangle)$，且 $1-r\le|1-\langle u,a\rangle|\le1+r$，直接得到第一对不等式。由 (154.3)，
$$
                      |k_a(z)|^2=c_\alpha\frac{\delta(a)^p}
                                                           {|1-\langle z,a\rangle|^{2p}} .
$$
代分母的上界 $\delta(a)/(1-r)$，因 $p>0$，得到 $|k_a(z)|^2\ge c_\alpha(1-r)^{2p}\delta(a)^{-p}$，即所求。

</div>

<div data-mb-solution="ch154-ex05-answer" data-mb-for="ch154-ex05">

**154.5** 由 (154.8) 的乘子模平方与 (154.5) 相同，
$$
                 \|U_af\|_\alpha^2
                   =\int_{\mathbb B^n}|f(\Phi_a(u))|^2
                           \frac{\delta(a)^p}{|1-\langle u,a\rangle|^{2p}}dV_\alpha(u)
                   =\int_{\mathbb B^n}|f(z)|^2dV_\alpha(z).
$$
在 $|u|<r$ 上限制积分仍给相同变换，只是右侧集合变成 $D(a,r)$。中心球的普通均值不等式常数仅依赖 $n,r$，且 $\delta(u)^\alpha$ 在该球有依赖 $\alpha,r$ 的统一正下界。由 $U_af(0)=\delta(a)^{p/2}f(a)$，将均值不等式变换回去得到 (154.9)，常数只由中心球的固定数据决定，与 $a$ 无关。

</div>

[返回第一百五十四章习题](154_weighted_ball_bergman_and_automorphism_geometry.md#习题)

## 第一百五十五章

<div data-mb-solution="ch155-ex01-answer" data-mb-for="ch155-ex01">

**155.1** 积分为 $c|f(z_0)|^2$，因此由再生核点评价极值，$\|J_\mu\|^2=cK_\alpha(z_0,z_0)=c c_\alpha\delta(z_0)^{-p}$，取平方根得范数。其值域 $L^2(\mu)$ 为一维，故有界有限秩算子紧。核测试量
$$
               B_\mu(a)=c|k_a(z_0)|^2=
                        c c_\alpha\frac{\delta(a)^p}{|1-\langle z_0,a\rangle|^{2p}}.
$$
因 $|1-\langle z_0,a\rangle|\ge1-|z_0|>0$ 且 $p>0$，可见 $|a|\to1$ 时 $B_\mu(a)\to0$。

</div>

<div data-mb-solution="ch155-ex02-answer" data-mb-for="ch155-ex02">

**155.2** 判据中质量比例与 $\delta(a)^{\beta-\alpha}$ 可比。$\alpha=1,\beta=-1/2$ 时指数 $-3/2<0$，边界比例发散，嵌入不有界当然不紧。$\beta=1$ 时指数零，比例有界但不趋于零，所以嵌入有界而不紧。$\beta=3$ 时指数 $2>0$，比例有界并在边界趋零；嵌入有界且紧。

</div>

<div data-mb-solution="ch155-ex03-answer" data-mb-for="ch155-ex03">

**155.3** 对多项式 $P$，由再生性 $\langle P,k_a\rangle=P(a)/\sqrt{K_\alpha(a,a)}$，分子有界，分母 $=\sqrt{c_\alpha}\delta(a)^{-p/2}$ 在边界增长至无穷，故内积趋零。任给 $f$ 和 $\epsilon>0$，取多项式 $P$ 使 $\|f-P\|<\epsilon$；因为 $\|k_a\|=1$，有 $|\langle f,k_a\rangle-\langle P,k_a\rangle|\le\epsilon$，再令 $a$ 趋边界、$\epsilon\downarrow0$ 得弱收敛。归一化核的范数恒为 $1$，所以不可能范数收敛到零。紧算子必须将这种有界弱零序列映为范数零序列，而核在小球中保持足够质量；这同时提供定理 155.2 必要性的检测量。

</div>

<div data-mb-solution="ch155-ex04-answer" data-mb-for="ch155-ex04">

**155.4** 设 $z\in D(a,r)$，由 (154.6) 有 $\delta(z)\le C_r\delta(a)$。当 $|a|$ 充分接近 $1$，右侧小于 $1-R_0^2$，故 $|z|>R_0$，小球与测度支撑不交，从而质量为零，满足 (155.3)。独立地，若 $f_j$ 为有界弱零序列，则在闭球 $|z|\le R_0$ 上一致趋零，因此 $\int|f_j|^2d\mu\le\mu(\mathbb B^n)\sup_{|z|\le R_0}|f_j(z)|^2\to0$。嵌入有界由点评价紧集上一致估计得到；任意有界序列可取弱收敛子列，再对其差于弱极限使用上述性质，故像有范数收敛子列，嵌入紧。

</div>

<div data-mb-solution="ch155-ex05-answer" data-mb-for="ch155-ex05">

**155.5** 归一化核在 $D(a_j,r)$ 上满足 $|k_{a_j}|^2\ge c_r\delta(a_j)^{-p}$。故
$$
                         \|J_\mu k_{a_j}\|^2
                             \ge c_r\delta(a_j)^{-p}\mu(D(a_j,r))
                             \ge c_rc>0.
$$
另一方面 $k_{a_j}$ 弱趋零，且嵌入已知有界。若它紧，则像的范数必须趋零，与此严格正下界矛盾。所以该嵌入不紧；无须计算任何特定函数的测度积分。

</div>

[返回第一百五十五章习题](155_bergman_carleson_measures_and_compact_embeddings.md#习题)

## 第一百五十六章

<div data-mb-solution="ch156-ex01-answer" data-mb-for="ch156-ex01">

**156.1** 因 $\mu$ 正，(156.2) 右端在交换 $f,g$ 后变为原式共轭，所以 $\langle T_\mu f,g\rangle=\overline{\langle T_\mu g,f\rangle}$，即有界自伴随；代 $g=f$ 得 $\langle T_\mu f,f\rangle=\int|f|^2d\mu\ge0$，为非负算子。若它有界，则 $\int|f|^2d\mu\le\|T_\mu\|\|f\|_\alpha^2$，得到 Carleson 条件。反之 Carleson 条件使 $J_\mu$ 有界，$T_\mu=J_\mu^*J_\mu$ 有界且给 (156.2)。正算子的范数等于单位向量二次型上确界，故 $\|T_\mu\|$ 精确等于最佳 Carleson 积分常数。

</div>

<div data-mb-solution="ch156-ex02-answer" data-mb-for="ch156-ex02">

**156.2** 若 $J_\mu f=0$，则 $T_\mu f=0$；反之若 $T_\mu f=0$，由 $\|J_\mu f\|^2=\langle T_\mu f,f\rangle=0$，也有 $J_\mu f=0$。若 $J_\mu$ 紧，则 $J_\mu^*$ 有界，与紧算子复合得 $T_\mu$ 紧。反向若 $T_\mu$ 紧，对任何有界弱零序列 $f_j$，有 $\|T_\mu f_j\|\to0$。关键估计为
$$
                     \|J_\mu f_j\|^2=\langle T_\mu f_j,f_j\rangle
                                  \le\|T_\mu f_j\|\sup_j\|f_j\|\longrightarrow0 .
$$
对任意有界序列，先取弱收敛子列（Hilbert 空间单位球弱序列紧），再减其弱极限，得像序列有范数收敛子列。故 $J_\mu$ 紧。

</div>

<div data-mb-solution="ch156-ex03-answer" data-mb-for="ch156-ex03">

**156.3** 无权单位圆盘核 $K(a,b)=\pi^{-1}(1-a\bar b)^{-2}$。$T_\mu f=c f(b)K(\cdot,b)$，唯一非零特征值为 $cK(b,b)=c/(\pi(1-|b|^2)^2)$，迹等于该值。归一化核 $k_a(z)=\pi^{-1/2}(1-|a|^2)(1-z\bar a)^{-2}$，所以
$$
                       \widetilde T_\mu(a)=c|k_a(b)|^2
                          =\frac{c}{\pi}\frac{(1-|a|^2)^2}{|1-b\bar a|^4}.
$$
当 $c=0$ 时算子为零，不存在非零特征值；题设的正点质量情形为 $c>0$。

</div>

<div data-mb-solution="ch156-ex04-answer" data-mb-for="ch156-ex04">

**156.4** 依核对角公式，迹类条件 (156.5) 为
$\int_{\mathbb B^n}(1-|z|^2)^{\beta-p}dV(z)<\infty$，
取 $t=|z|^2$ 后等价于 $\int_0^1t^{n-1}(1-t)^{\beta-p}dt<\infty$。在 $t=0$ 处指数 $n-1\ge0$，总可积；在 $t=1$ 处可积恰当且仅当 $\beta-p>-1$，即 $\beta-\alpha>n$。第 155.4 节给有界性 $\beta\ge\alpha$、紧性 $\beta>\alpha$；迹类要求严格更强，等号 $\beta-\alpha=n$ 时积分对数发散。

</div>

<div data-mb-solution="ch156-ex05-answer" data-mb-for="ch156-ex05">

**156.5** 恒等算子 $\widetilde I(a)=\|k_a\|^2=1$。而
$$
                         \int d\tau(a)
                              =c_\alpha\int_{\mathbb B^n}
                                         \delta(a)^{-p+\alpha}dV(a)
                              =c_\alpha\int_{\mathbb B^n}
                                             \delta(a)^{-n-1}dV(a)=\infty
$$
（靠近球面积分发散）。对于 $P_b$，其 Berezin 变换为 $\langle P_b k_a,k_a\rangle=|\langle k_a,k_b\rangle|^2$；由 (156.6) 用 $f=k_b$，积分等于 $\|k_b\|^2=1$。它与秩一正交投影的迹为 $1$ 一致。

</div>

[返回第一百五十六章习题](156_positive_bergman_toeplitz_and_trace_criteria.md#习题)

## 第一百五十七章

<div data-mb-solution="ch157-ex01-answer" data-mb-for="ch157-ex01">

**157.1** 若 $\nu\ne\gamma$，取 $j$ 使 $\nu_j-\gamma_j\ne0$，旋转第 $j$ 个坐标 $z_j\mapsto e^{i\theta}z_j$。测度不变，积分 $I_{\nu,\gamma}=\int z^\nu\overline{z^\gamma}d\mu$ 等于 $e^{i(\nu_j-\gamma_j)\theta}I_{\nu,\gamma}$。取使相位不为 $1$ 的 $\theta$ 即迫使它为零。在各对角项，利用 $z=\sqrt t\,\xi$ 得 $\int |z^\nu|^2d\mu=b_\nu\int t^{|\nu|}d\rho(t)$。原加权测度同样分离为球面概率和径向密度 $\pi^n t^{n-1}(1-t)^\alpha/\Gamma(n)$，所以范数平方为 $b_\nu\pi^n B(|\nu|+n,\alpha+1)/\Gamma(n)$。相除即给 (157.2)，只依总次数。

</div>

<div data-mb-solution="ch157-ex02-answer" data-mb-for="ch157-ex02">

**157.2** (157.5) 给 $\lambda_k=\Gamma(3)\Gamma(k+3)/(\Gamma(1)\Gamma(k+5))=2/((k+3)(k+4))$，重数 $N_k=\binom{k+1}{1}=k+1$。该序列有界、趋零，故有界且紧。迹求和 $\sum_k(k+1)\lambda_k$ 与 $\sum_{k\ge1}1/k$ 可比，发散，故不是迹类；Hilbert–Schmidt 求和 $\sum_k(k+1)\lambda_k^2$ 与 $\sum_{k\ge1}1/k^3$ 可比，收敛，故属于 Hilbert–Schmidt 类。也与 $s(\beta-\alpha)>n$ 在 $s=1,2$ 两种值下分别失败、成立相符。

</div>

<div data-mb-solution="ch157-ex03-answer" data-mb-for="ch157-ex03">

**157.3** $\beta-\alpha=1$，维数 $n=3$，故条件为 $s>3$。当 $s=3$，$\lambda_k\asymp k^{-1}$ 且 $N_k=\binom{k+2}{2}\asymp k^2$，因此 $\sum N_k\lambda_k^3$ 与 $\sum 1/k$ 可比并发散，临界值不属于 $\mathcal S_3$。对任意 $0<s<3$ 也发散；对 $s>3$ 收敛。由于权重差为正，算子虽紧却不属于较小指数的 Schatten 类。

</div>

<div data-mb-solution="ch157-ex04-answer" data-mb-for="ch157-ex04">

**157.4** 由 (157.5)，$\lambda_k=\Gamma(4)\Gamma(k+3)/(\Gamma(2)\Gamma(k+5))=6/((k+3)(k+4))$，次数重数为一。迹为收敛级数
$$
                 \sum_{k=0}^\infty 6\left(\frac1{k+3}-\frac1{k+4}\right)
                                       =6\cdot\frac13=2.
$$
公式 (157.8) 给 $\Gamma(1+1+1)\Gamma(3-1-1)/(\Gamma(1+1)\Gamma(3-1))=2\cdot1/(1\cdot1)=2$，一致。

</div>

<div data-mb-solution="ch157-ex05-answer" data-mb-for="ch157-ex05">

**157.5** 原点单位点质量满足 $\int t^0d\rho=1$，而对每个 $k>0$ 的矩为零。由 (157.2)，
$$
                     \lambda_0=\frac{\Gamma(n)}{\pi^n B(n,\alpha+1)}
                           =\frac{\Gamma(n+\alpha+1)}{\pi^n\Gamma(\alpha+1)}
                           =c_\alpha,\qquad\lambda_k=0\ (k>0).
$$
零次空间仅一维，非零谱只有 $c_\alpha$，所以秩一，迹为 $c_\alpha$。第 156 章迹公式独立给 $\int K(z,z)d\delta_0(z)=K(0,0)=c_\alpha$，一致。

</div>

[返回第一百五十七章习题](157_radial_toeplitz_spectra_and_schatten_thresholds.md#习题)

## 第一百五十八章

<div data-mb-solution="ch158-ex01-answer" data-mb-for="ch158-ex01">

**158.1** 对 $f\in\mathcal H$，$M_\phi f=PM_\phi f+(I-P)M_\phi f$ 两部分正交，所以
$$
                 \langle H_\phi^*H_\phi f,f\rangle
                    =\|\phi f\|^2-\|T_\phi f\|^2
                    =\langle (T_{|\phi|^2}-T_\phi^*T_\phi)f,f\rangle .
$$
两算子自伴随，由极化恒等式得 (158.3)。当 $\phi=z_j$ 全纯有界，$H_{z_j}=0$，故 $T_{|z_j|^2}=T_{z_j}^*T_{z_j}$。又 $T_{\bar z_j}=T_{z_j}^*$；对 $\phi=\bar z_j$ 应用同一公式，得 $H_{\bar z_j}^*H_{\bar z_j}=T_{z_j}^*T_{z_j}-T_{z_j}T_{z_j}^*$，即 (158.4)。

</div>

<div data-mb-solution="ch158-ex02-answer" data-mb-for="ch158-ex02">

**158.2** $p=2,\nu_1=k$，故由 (158.6)，$\ell_{k,1}=1/((k+1)(k+2))$。Hilbert–Schmidt 范数平方为奇异值平方之和，
$$
                        \|H_{\bar z}\|_{\mathcal S_2}^2
                         =\sum_{k=0}^\infty\frac1{(k+1)(k+2)}
                         =\sum_{k=0}^\infty\left(\frac1{k+1}-\frac1{k+2}\right)=1.
$$
但迹类需要奇异值本身可和，而 $\sqrt{\ell_{k,1}}\asymp(k+1)^{-1}$，其和发散。因此 $H_{\bar z}\in\mathcal S_2$ 但不属于 $\mathcal S_1$。

</div>

<div data-mb-solution="ch158-ex03-answer" data-mb-for="ch158-ex03">

**158.3** $p=3$。对 $\nu=(0,k)$，分子 $p+k-1-\nu_1=k+2$，所以 $\ell_{(0,k),1}=1/(k+3)\asymp k^{-1}$。对 $\nu=(k,0)$，分子为 $2$，所以 $\ell_{(k,0),1}=2/((k+3)(k+2))\asymp k^{-2}$。前者的第一坐标指数为零，两个乘法范数项之间缺少主要抵消；后者退化为所有次数在第一坐标上的一元型情形，抵消更强。

</div>

<div data-mb-solution="ch158-ex04-answer" data-mb-for="ch158-ex04">

**158.4** 复维 $n=3\ge2$，由 (158.8) 只有 $s>6$ 才属于 $\mathcal S_s$。故不属于 $\mathcal S_2$ 或 $\mathcal S_6$，但属于 $\mathcal S_7$。临界 $s=6$ 时，每个总次数层中至少有 $c k^{2}$ 个指标满足 $\ell_{\nu,j}\ge c'/k$，因而其奇异值六次幂之和至少为常数倍 $k^2 k^{-3}=k^{-1}$，由调和级数发散；严格大于 $6$ 才收敛。

</div>

<div data-mb-solution="ch158-ex05-answer" data-mb-for="ch158-ex05">

**158.5** 合并算子记为 $Hf=(H_{\bar z_1}f,\ldots,H_{\bar z_n}f)$，则 $H^*H=\sum_jH_{\bar z_j}^*H_{\bar z_j}$，各项在同一单项式基对角。对总次数 $k$，$\sum_j\nu_j=k$，故特征值和为
$$
                             \frac{k+n}{p+k}-\frac{k}{p+k-1}
                                    =\frac{n}{p+k}-\frac{k}{(p+k)(p+k-1)}.
$$
这就是第 158.4 节公式。当 $n=2$，特征值为正且与 $k^{-1}$ 可比，总次数重数为 $k+1$，故奇异值的 $s$ 次幂求和等价于 $\sum_{k\ge1} k^{1-s/2}$，收敛当且仅当 $1-s/2<-1$，即 $s>4$。

</div>

[返回第一百五十八章习题](158_bergman_coordinate_hankel_and_schatten_thresholds.md#习题)

## 第一百五十九章

<div data-mb-solution="ch159-ex01-answer" data-mb-for="ch159-ex01">

**159.1** 对 $\mathcal H$ 中的向量 $u$，在两乘法算子间插入单位分解，得
$$
 (I-P)M_fM_gu=(I-P)M_fPM_gu+(I-P)M_f(I-P)M_gu
             =H_fT_gu+(I-P)M_fH_gu .
$$
另有 $T_{fg}u=PM_fPM_gu+PM_f(I-P)M_gu=T_fT_gu+H_{\bar f}^*H_gu$，因为 $H_{\bar f}^*=PM_f|_{\mathcal H^\perp}$。移项得 $T_fT_g-T_{fg}=-H_{\bar f}^*H_g$。负号来自这里的移项，而不是 Hankel 定义中任意的符号选择。

</div>

<div data-mb-solution="ch159-ex02-answer" data-mb-for="ch159-ex02">

**159.2** 全纯坐标和常数的 Hankel 算子为零，反全纯坐标的 Hankel 算子由第 158 章为紧。若 $H_f,H_g$ 紧，由 (159.1) 第一式的两项均为有界算子与紧算子的复合，故 $H_{fg}$ 紧。再利用 $H$ 对符号的线性，有限坐标多项式的 Hankel 算子都紧。Stone–Weierstrass 定理给这些多项式在球面闭包的连续复值函数上关于一致范数稠密；因为 $\|H_f-H_g\|\le\|f-g\|_\infty$，一致逼近给算子范数极限，而紧算子的范数极限仍紧，完成推广。

</div>

<div data-mb-solution="ch159-ex03-answer" data-mb-for="ch159-ex03">

**159.3** $f$ 连续且在球面为零，故由 (159.4) $T_f$ 紧。它不是零算子，例如 $\langle T_f1,1\rangle=\int(1-|z|^2)dV_\alpha(z)>0$。作为正测度 Toeplitz，它对应 $\beta=\alpha+1$，由 (157.5) 得
$$
                         \lambda_k=\frac{\Gamma(\alpha+2)}{\Gamma(\alpha+1)}
                                       \frac{\Gamma(k+n+\alpha+1)}
                                            {\Gamma(k+n+\alpha+2)}
                                  =\frac{\alpha+1}{k+n+\alpha+1}>0 .
$$
该序列趋零，提供紧性的独立谱证明。

</div>

<div data-mb-solution="ch159-ex04-answer" data-mb-for="ch159-ex04">

**159.4** 若 $n=1$，球面上 $|z_1|^2\equiv1$，故 (159.5) 和定理 159.1 给 $\|T_f\|_{\mathrm e}=1,\ \sigma_{\mathrm e}(T_f)=\{1\}$。若 $n\ge2$，对于任意 $s\in[0,1]$，可取 $z=(\sqrt{s},\sqrt{1-s},0,\ldots,0)$，它在球面上且 $|z_1|^2=s$，故边界像为 $[0,1]$，最大模仍是 $1$。因此 $\|T_f\|_{\mathrm e}=1,\ \sigma_{\mathrm e}(T_f)=[0,1]$。

</div>

<div data-mb-solution="ch159-ex05-answer" data-mb-for="ch159-ex05">

**159.5** 因 $fg-1$ 在球面上为零，(159.4) 给 $T_{fg}-I$ 紧；由 (159.1) 与连续符号 Hankel 紧性，$T_fT_g-T_{fg}$、$T_gT_f-T_{gf}$ 均紧，所以 $T_fT_g-I$、$T_gT_f-I$ 均紧，$T_g$ 是模紧算子的参数逆。这仅给 Atkinson 意义下 Fredholm 性，不强制核与余核都为零。例如一元圆盘上 $f=z,g=\bar z$，边界 $fg=1$；但 $T_z$ 是乘以 $z$，其像函数在原点均为零，所以常数 $1$ 不在像中，算子并非可逆。

</div>

[返回第一百五十九章习题](159_continuous_toeplitz_symbols_and_essential_spectrum.md#习题)

## 第一百六十章

<div data-mb-solution="ch160-ex01-answer" data-mb-for="ch160-ex01">

**160.1** 由 (160.2)，像测度是 $\|h\|_\beta^2\delta_a$，这里 $\delta_a$ 表示点 $a$ 的 Dirac 测度，因为 $a\in E$ 时整个球都在 $\varphi^{-1}(E)$ 中，否则逆像为空。$Wf=f(a)h$，当 $h\ne0$ 时像空间为一维的 $\mathbb C h$（常数测试表明像非零），故紧。由
$$
 |f(a)|\le \|f\|_\alpha\sqrt{K_\alpha(a,a)}
$$
且归一化核 $k_a^\alpha$ 达到等号，得到 $\|W\|=\|h\|_\beta\sqrt{K_\alpha(a,a)}$。

</div>

<div data-mb-solution="ch160-ex02-answer" data-mb-for="ch160-ex02">

**160.2** 有界或紧都要求常数 $1$ 的像 $h$ 属于目标空间 $A^2_\beta$。若该条件成立，则 (160.2) 是有限测度且集中在紧内部闭球 $|w|\le R$ 上，由定理 155.2 它是消失 Carleson 测度。定理 160.1 给 $W$ 紧，当然也有界。亦可用点评价估计得 $\|W\|\le\|h\|_\beta\sup_{|w|\le R}\sqrt{K_\alpha(w,w)}$，再用有界弱零序列在该球上的一致收敛证明紧性。

</div>

<div data-mb-solution="ch160-ex03-answer" data-mb-for="ch160-ex03">

**160.3** 像测度是 $dV_\beta$，而 (154.3 节) 小球体积与 $\delta(a)^{n+1+\beta}$ 可比。因此 (160.4) 中的比值与 $\delta(a)^{\beta-\alpha}$ 可比。当 $\beta=\alpha$，比值上下有正常数界，得到有界但不紧；$\beta>\alpha$ 时比值有界且趋零，得到紧；$\beta<\alpha$ 时比值在边界无界，否定有界性，故也不能是紧算子。

</div>

<div data-mb-solution="ch160-ex04-answer" data-mb-for="ch160-ex04">

**160.4** 因 $\phi_a$ 反身，由代换 $w=\phi_a(z)$，
$$
 \|C_{\phi_a}f\|_\alpha^2
 =\int |f(w)|^2\frac{(1-|a|^2)^p}{|1-\langle w,a\rangle|^{2p}}\,dV_\alpha(w)
 \le \left(\frac{1+|a|}{1-|a|}\right)^p\|f\|_\alpha^2.
$$
最后一步用了 $|1-\langle w,a\rangle|\ge1-|a|$ 及 $1-|a|^2=(1-|a|)(1+|a|)$。开平方得所求上界。$C_{\phi_a}$ 有有界逆自身，$U_a$ 有有界逆 $U_a^*$（定理 160.2），故两者都不紧，否则与逆复合会使无限维空间恒等算子紧。

</div>

<div data-mb-solution="ch160-ex05-answer" data-mb-for="ch160-ex05">

**160.5** 此时 $n=2,\ p=3$。因 $\Gamma(k+3)=(k+2)!$，(160.8) 变为
$$
 \frac{4^k k!(k+2)!}{(2k+2)!}
 =\frac{4^k}{\binom{2k}{k}}\frac{(k+1)(k+2)}{(2k+1)(2k+2)}
 \sim \frac{\sqrt{\pi k}}4 .
$$
有理因子极限 $1/4$，中央二项式渐近给剩下的平方根增长。它是范数**平方**比，实际范数比以 $k^{1/4}$ 的阶增长。这已经说明这些测试函数上没有统一有界常数。

</div>

[返回第一百六十章习题](160_bergman_weighted_composition_and_pullback_measures.md#习题)

## 第一百六十一章

<div data-mb-solution="ch161-ex01-answer" data-mb-for="ch161-ex01">

**161.1** 内积对第一变量线性，所以第二变量中的标量 $\overline{h(z)}$ 产生外面的 $h(z)$：
$$
 \langle f,W^*K_z^\beta\rangle_\alpha
 =h(z)f(\varphi(z))
 =\langle f,\overline{h(z)}K_{\varphi(z)}^\alpha\rangle_\alpha.
$$
由任意 $f$ 测试得到向量等式。再将左侧核向量归一化，利用 $\|K_w^\gamma\|^2=K_\gamma(w,w)$，即
$$
 \|W^*k_z^\beta\|_\alpha^2
 =|h(z)|^2\frac{K_\alpha(\varphi(z),\varphi(z))}{K_\beta(z,z)}.
$$
第 154 章核对角公式将它变为 (161.2)。由于 $k_z^\beta$ 为单位向量，若 $W$ 有界，上式至多 $\|W^*\|^2=\|W\|^2$，因而统一有界。

</div>

<div data-mb-solution="ch161-ex02-answer" data-mb-for="ch161-ex02">

**161.2** 本例 $W$ 是恒等，标准单项式基每项的像范数平方均为 $1$，所以 Hilbert–Schmidt 级数发散。积分判据也同样给
$$
 \int_{\mathbb B^n}K_\alpha(z,z)\,dV_\alpha(z)
 =c_\alpha\int_{\mathbb B^n}(1-|z|^2)^{-n-1}\,dV(z)=\infty,
$$
因为在靠近球面的区域径向积分具有 $\int^{1}(1-r^2)^{-n-1}dr$ 的发散性。由 (161.3) 核比恒为 $1$，故 $\|W\|_{\mathrm e}\ge1$；取零紧算子给上界 $\|W\|=1$，因此本质范数恰为 $1$。

</div>

<div data-mb-solution="ch161-ex03-answer" data-mb-for="ch161-ex03">

**161.3** (161.4) 核对角不依赖积分变量，得到
$$
 I=K_\alpha(a,a)\int|h(z)|^2dV_\beta(z)
   =K_\alpha(a,a)\|h\|_\beta^2<\infty.
$$
故 Hilbert–Schmidt 范数为 $\sqrt{K_\alpha(a,a)}\|h\|_\beta$，与 (160.5) 的算子范数相同。这是一个秩至多一的算子，至多只有一个非零奇异值；即使 $h=0$ 两个范数也都为零。

</div>

<div data-mb-solution="ch161-ex04-answer" data-mb-for="ch161-ex04">

**161.4** 第 161.3 节给 $\|W\|=1$，因为所有特征值至多 $1$ 且常数特征值为 $1$。三个坐标的收缩率为 $1/2,1/3,0$，全都小于一，所以紧，并且
$$
 \|W\|_{\mathcal S_2}^2
  =\frac{1}{(1-1/4)(1-1/9)(1-0)}=\frac32 .
$$
对任意 $s>0$，其奇异值的 $s$ 次方和为 $(1-2^{-s})^{-1}(1-3^{-s})^{-1}$，有限，故属于每个 $\mathcal S_s$。

</div>

<div data-mb-solution="ch161-ex05-answer" data-mb-for="ch161-ex05">

**161.5** 单项式对角展开给特征值 $2^{-(\nu_2+\cdots+\nu_n)}$（$n=1$ 时空和为零），均在 $[0,1]$，常数给范数 $1$。第一坐标的无限多个标准单项式均为不动向量，所以不紧。取 $z=t\mathbf e_1$、$t\uparrow1$，映射在这些点上为恒等；因同权重，(161.3) 的核比等于 $1$，得到本质范数至少为 $1$。它又不超过算子范数 $1$，故恰为 $1$。

</div>

[返回第一百六十一章习题](161_composition_hilbert_schmidt_and_kernel_adjoints.md#习题)

## 第一百六十二章

<div data-mb-solution="ch162-ex01-answer" data-mb-for="ch162-ex01">

**162.1** 对紧集 $K\subset\mathbb D$，存在 $R<1$ 使 $|y|\le R$ 于 $K$，所以 $F^{-1}(K)$ 为闭集且包含于 $|z|\le R^{1/m}<1$，从而紧，映射适当。$J_F(z)=mz^{m-1}$ 不恒零，唯一临界点为 $0$，其像即临界值集合 $B=\{0\}$，是由 $y=0$ 定义的真解析超曲面。每个非零圆盘内的 $y$ 有恰好 $m$ 个不同的 $m$ 次根，都在圆盘内，故次数 $d=m$；纤维 $F^{-1}(\{0\})$ 只有一个点。

</div>

<div data-mb-solution="ch162-ex02-answer" data-mb-for="ch162-ex02">

**162.2** 每一局部定义函数是非恒零全纯函数；若其零集含开集，恒等原理将使其恒为零，矛盾。所以 $B$ 无内部。在任意局部定义邻域内选凸球 $Q$，对于两点 $u,v\in Q\setminus B$，连接它们的复仿射直线上，定义函数不恒零（例如在 $u$ 非零），故零点离散。$Q$ 与该直线的交为凸圆盘；连接两点的内线段可绕开其上有限个零点，得到圆盘去零集内道路。由于连通欧氏开域本身道路连通，沿原来连接两端的道路取有限相交小凸球，每个相邻交集取一不在 $B$ 的点（交集开且 $B$ 无内部），逐段应用刚才的局部道路并拼接即得。

</div>

<div data-mb-solution="ch162-ex03-answer" data-mb-for="ch162-ex03">

**162.3** 局部双全纯保证每个纤维点为该纤维的孤立点；适当性保证纤维紧。若紧纤维有无限多个点，就可取不同点的序列并提取收敛子列，极限仍在纤维中，它便不是孤立点，矛盾。故纤维有限。对各纤维点选不相交反函数邻域，若任意缩小目标邻域仍有额外原像，则可取 $y_j\to y_0$、$F(x_j)=y_j$，而 $x_j$ 均不在已选邻域内。值序列及极限构成紧集，适当性给原像子列收敛到 $F^{-1}(y_0)$ 中一点；该点有一个已选开邻域，子列最终进入其中，矛盾。

</div>

<div data-mb-solution="ch162-ex04-answer" data-mb-for="ch162-ex04">

**162.4** 复导数矩阵为 $\operatorname{diag}(2z_1,3z_2^2)$，故 $J_F=6z_1z_2^2$。正常值两个坐标均非零时共有 $2\cdot3=6$ 个原像，次数为 $6$。由 Fubini 和圆盘极坐标积分，
$$
 \int_{\mathbb D^2}|J_F|^2dV
  =36\left(\int_{\mathbb D}|z_1|^2dA_1\right)
      \left(\int_{\mathbb D}|z_2|^4dA_2\right)
  =36\frac{\pi}{2}\frac{\pi}{3}=6\pi^2 .
$$
这恰为覆盖次数乘目标体积。

</div>

<div data-mb-solution="ch162-ex05-answer" data-mb-for="ch162-ex05">

**162.5** 原域被积函数为 $m^2|z|^{2mk+2m-2}$，极坐标直接给
$$
 2\pi m^2\int_0^1r^{2m(k+1)-1}dr=\frac{m\pi}{k+1}.
$$
而 (162.2) 给 $m\int_{\mathbb D}|y|^{2k}dA(y)=m\pi/(k+1)$，完全一致。乘上 $|J_F|^2$ 后，即使像点有 $m$ 个不同原像，体积公式也没有遗失任何一层。

</div>

[返回第一百六十二章习题](162_finite_branched_holomorphic_coverings_and_degree.md#习题)

## 第一百六十三章

<div data-mb-solution="ch163-ex01-answer" data-mb-for="ch163-ex01">

**163.1** 设圆盘中心 $0$，在 $0<|z|<R$ 上写 $f=\sum_{\ell\in\mathbb Z}a_\ell z^\ell$。在任意固定小半径 $r$ 上由 Laurent 展开的绝对一致收敛及角向 Parseval 等式，
$$
 \frac1{2\pi}\int_0^{2\pi}|f(re^{i\theta})|^2d\theta
  =\sum_{\ell\in\mathbb Z}|a_\ell|^2r^{2\ell}.
$$
若 $a_{-m}\ne0$，$m\ge1$，则对 $0<r<\rho<R$ 作极坐标径向积分时下界至少为 $2\pi|a_{-m}|^2\int_0^\rho r^{1-2m}dr=\infty$。这与平方可积矛盾，特别 $m=1$ 时该积分是对数发散。所有负次项均消失，所得 Taylor 级数在整个圆盘解析，即为唯一延拓。

</div>

<div data-mb-solution="ch163-ex02-answer" data-mb-for="ch163-ex02">

**163.2** 对 $g\in A^2(\Omega')$，(162.2) 第二式给
$$
 \|Ug\|_\Omega^2=d^{-1}\int_\Omega|J_F|^2|g\circ F|^2dV
 =\|g\|_{\Omega'}^2.
$$
因此 $U$ 为等距且范数为 $1$（原空间非零时；若原空间为零，范数为 $0$）。其像闭，因为像中的 Cauchy 序列对应原空间中的 Cauchy 序列，而原空间完备。对正常值 $y$，
$$
 VUg(y)=\frac1d\sum_j J_{G_j}(y)J_F(G_j(y))g(F(G_j(y)))=g(y)
$$
因各项链式法则乘积都为 $1$。延拓后的两函数全纯且在稠密开集一致，所以在全域相等。

</div>

<div data-mb-solution="ch163-ex03-answer" data-mb-for="ch163-ex03">

**163.3** $m=3$ 时，$Ue_k=e_{3k+2}$。由于正交基系数的内积关系，$U^*e_\ell=e_k$ 当 $\ell=3k+2$，否则 $U^*e_\ell=0$。依次为 $U^*e_0=0,\ U^*e_1=0,\ U^*e_2=e_0,\ U^*e_3=0,\ U^*e_4=0,\ U^*e_5=e_1$。非零情形恰是 $\ell\equiv2\pmod3$，相应的 $k=(\ell-2)/3$。

</div>

<div data-mb-solution="ch163-ex04-answer" data-mb-for="ch163-ex04">

**163.4** 多圆盘标准单项式为 $e_\nu(z)=\prod_j\sqrt{(\nu_j+1)/\pi}\,z_j^{\nu_j}$。由 (162.3)，$d=\prod_jm_j$，所以
$$
 Ue_\nu(z)=\prod_j\sqrt{\frac{m_j(\nu_j+1)}{\pi}}\,
                           z_j^{m_j\nu_j+m_j-1}.
$$
这就是指标 $\ell_j=m_j\nu_j+m_j-1$ 的标准单项式。故像空间由所有逐坐标满足 $\ell_j\equiv m_j-1\pmod{m_j}$ 的标准单项式闭张成。逐坐标求和得到
$$
  K_{\operatorname{ran}U}(z,x)
   =\prod_{j=1}^n \frac{m_j(z_j\bar x_j)^{m_j-1}}
                       {\pi(1-(z_j\bar x_j)^{m_j})^2},
$$
也与 (163.6) 中的 Jacobian 乘积和次数归一一致。

</div>

<div data-mb-solution="ch163-ex05-answer" data-mb-for="ch163-ex05">

**163.5** 局部逆分支为 $G_1(y)=\xi$、$G_2(y)=-\xi$，导数分别为 $1/(2\xi)$ 和 $-1/(2\xi)$。因而
$$
 \begin{aligned}
 \sum_j J_{G_j}(y)K_{\mathbb D}(G_j(y),x)
 &=\frac1{2\pi\xi}
     \left(\frac1{(1-\xi\bar x)^2}-\frac1{(1+\xi\bar x)^2}\right)\\
 &=\frac{2\bar x}{\pi(1-y\bar x^2)^2}
   =\overline{2x}\,K_{\mathbb D}(y,x^2).
 \end{aligned}
$$
所得不依赖 $\xi$ 的选择，恰是 (163.5) 右侧；$y\to0$ 时趋于 $2\bar x/\pi$。两局部逆导数单独可能在 $\xi\to0$ 时发散，但其带核求和的奇异部分已经抵消。

</div>

[返回第一百六十三章习题](163_bergman_kernels_under_finite_proper_maps.md#习题)

## 第一百六十四章

<div data-mb-solution="ch164-ex01-answer" data-mb-for="ch164-ex01">

**164.1** 由 (164.1) 得
$$
 \delta(e_1\wedge e_2\wedge e_3)
 =f_1e_2\wedge e_3-f_2e_1\wedge e_3+f_3e_1\wedge e_2.
$$
再作用一次，得到
$$
 f_1(f_2e_3-f_3e_2)-f_2(f_1e_3-f_3e_1)
       +f_3(f_1e_2-f_2e_1)=0.
$$
各基向量的两个系数符号相反，而环交换，所以抵消。这个逐项计算展示了一般 $\delta^2=0$ 所依赖的交换性和外代数符号。

</div>

<div data-mb-solution="ch164-ex02-answer" data-mb-for="ch164-ex02">

**164.2** 取 $b=e_1+e_2$，则 $\delta b=z+(1-z)=1$，所以 $S\xi=(e_1+e_2)\wedge\xi$。由 (164.2)，$\delta S\xi=\xi-(e_1+e_2)\wedge\delta\xi$，即 $\delta S+S\delta=I$。对任意循环 $\xi$ 得 $\xi=\delta S\xi$，故所有同调消失（包括 $H_0$，因为 $1$ 在生成理想中）。

</div>

<div data-mb-solution="ch164-ex03-answer" data-mb-for="ch164-ex03">

**164.3** $H_0=R/(z,w)\cong\mathbb C$，因为任意芽减去常数项后属于 $(z,w)$。一阶循环 $ae_1+be_2$ 满足 $za+wb=0$；令 $w=0$，得 $a(z,0)=0$，故 $a=wh$，代回得 $b=-zh$（整环中约去 $w$）。于是循环 $h(we_1-ze_2)$ 均等于 $\delta(-h e_1\wedge e_2)$，故 $H_1=0$。最高次循环若为 $ce_1\wedge e_2$，需 $cz=cw=0$；因 $z\ne0$ 且环为整环，所以 $c=0$，$H_2=0$。

</div>

<div data-mb-solution="ch164-ex04-answer" data-mb-for="ch164-ex04">

**164.4** 令一阶向量为 $ae_1+be_2$，则循环条件 $z(a+b)=0$ 给 $b=-a$，故循环模为 $R(e_1-e_2)$；边界是 $\delta(ce_1\wedge e_2)=cz(e_2-e_1)$，故 $H_1\cong R/(z)$。最高次数 $\delta(ce_1\wedge e_2)=0$ 强制 $cz=0$，因而 $c=0$，$H_2=0$。若只用一个方程 $z$，则 $H_0=R/(z)$ 同样成立，但一阶同调为零（乘以非零元 $z$ 单射）。所以重复方程没有改变零集和零次商环，却改变了这一复形的正次数同调。

</div>

<div data-mb-solution="ch164-ex05-answer" data-mb-for="ch164-ex05">

**164.5** 由 $\delta(ae_1+be_2)=z(za+wb)=0$，在整环中约去 $z$，令 $w=0$ 得 $a(z,0)=0$，故 $a=wh$，再代入得 $b=-zh$。循环模为 $R(we_1-ze_2)$。由于 $\delta(e_1\wedge e_2)=z^2e_2-zwe_1=-z(we_1-ze_2)$，边界是其中系数属于 $(z)$ 的元素，所以 $H_1\cong R/(z)$。取具体循环 $we_1-ze_2$，若它为边界，就存在芽 $c$ 满足 $1=-zc$（通过比较系数并在整环内约去非零元），代入原点矛盾。因此它不是边界。

</div>

[返回第一百六十四章习题](164_holomorphic_koszul_complex_and_local_exactness.md#习题)

## 第一百六十五章

<div data-mb-solution="ch165-ex01-answer" data-mb-for="ch165-ex01">

**165.1** 先由 (165.1) 得 $f_1h_1+f_2h_2=1$，并对其取 $\bar\partial$ 得 $f_1\bar\partial h_1+f_2\bar\partial h_2=0$。设 $\eta=h_1\bar\partial h_2-h_2\bar\partial h_1$，由第一式和第二式计算
$$
 -f_2\eta=\bar\partial h_1,\qquad
 f_1\eta=\bar\partial h_2.
$$
若 $\bar\partial v=\eta$，修正 $g_1=h_1+f_2v,\ g_2=h_2-f_1v$ 后，$f_1g_1+f_2g_2=f_1h_1+f_2h_2=1$，而 $\bar\partial g_1=\bar\partial h_1+f_2\eta=0$，$\bar\partial g_2=\bar\partial h_2-f_1\eta=0$。这验证在所给修正下两条性质确实同时成立。

</div>

<div data-mb-solution="ch165-ex02-answer" data-mb-for="ch165-ex02">

**165.2** 此时 $n=2,m=3,k=0,N=\min(2,3-0-1)=2$。由 (165.5)，$u_0\in C^{1,0},\ u_1\in C^{2,1},\ u_2\in C^{3,2}$，且 $\delta u_0=1,\ \delta u_1=\bar\partial u_0,\ \delta u_2=\bar\partial u_1$。最高形式次数给 $\bar\partial u_2=0$。第一次求解得到 $v_2\in C^{3,1}$ 满足 $\bar\partial v_2=u_2$，所以 $u'_1=u_1-\delta v_2$ 是 $\bar\partial$ 闭的，且 $\delta u'_1=\bar\partial u_0$。第二次求解得到 $v_1\in C^{2,0}$ 满足 $\bar\partial v_1=u'_1$。最后 $u'_0=u_0-\delta v_1$，有
$$
 \bar\partial u'_0=\bar\partial u_0-\delta u'_1=0,
 \qquad \delta u'_0=\delta u_0=1.
$$
所以 $u'_0$ 的三个全纯系数给全纯 Bezout 解。

</div>

<div data-mb-solution="ch165-ex03-answer" data-mb-for="ch165-ex03">

**165.3** 令 $b=\sum_jg_je_j$、$\xi=\sum_ja_je_j$，则 $\delta b=1,\ \delta\xi=0$。所以 $\delta(b\wedge\xi)=\delta b\wedge\xi-b\wedge\delta\xi=\xi$。具体的二次截面为
$$
 b\wedge\xi=\sum_{i<j}(g_i a_j-g_j a_i)e_i\wedge e_j.
$$
其系数均全纯，故这确是由全纯系数组合 Koszul 基本关系得到的边界。事实上有了全纯 Bezout 向量以后，(164.5) 的收缩同伦就能统一处理所有正次数，不必针对每个循环重新求解 $\bar\partial$。

</div>

<div data-mb-solution="ch165-ex04-answer" data-mb-for="ch165-ex04">

**165.4** 取 $h_j=\bar z_j/\sum_i |z_i|^2$，在穿孔球上分母始终正，$h_j$ 光滑且 $\sum_j z_jh_j=1$。假若另有全域全纯 $g_j$ 解，则用 $n\ge2$ 的 Hartogs 延拓把每个 $g_j$ 延拓到球内；恒等式由连续性在原点也成立，可是左侧各项均为零而右侧为 $1$，矛盾。因此这里光滑的收缩同伦存在，却无法获得全域全纯收缩同伦。

</div>

<div data-mb-solution="ch165-ex05-answer" data-mb-for="ch165-ex05">

**165.5** 由于 $1-z\ne0$ 在圆盘内，$g_1=1/(1-z),g_2=0$ 给全纯解。若有解的两个系数皆有界，记共同上界为 $M$，取实数 $r\uparrow1$，从等式可得
$$
 1=|(1-r)g_1(r)+(1-r)^2g_2(r)|
 \le M((1-r)+(1-r)^2)\longrightarrow0,
$$
矛盾。所以全纯存在性与具有某种范数上界的全纯解存在性必须区分。

</div>

[返回第一百六十五章习题](165_global_holomorphic_bezout_via_dbar_descents.md#习题)

## 第一百六十六章

<div data-mb-solution="ch166-ex01-answer" data-mb-for="ch166-ex01">

**166.1** 在原点，每个全纯芽模掉 $(z^3)$ 后只剩次数小于三的 Taylor 多项式，故基为 $1,\varepsilon,\varepsilon^2$（$\varepsilon$ 是 $z$ 的类），乘法为通常多项式乘法再把次数 $\ge3$ 的项删去。特别地 $\varepsilon^2\ne0,\ \varepsilon^3=0$。在任一 $a\ne0$ 的点处，$z$ 是芽环的单位，$z^3$ 也为单位，所以理想等于全芽环，商模为零。故该层支撑恰是原点。

</div>

<div data-mb-solution="ch166-ex02-answer" data-mb-for="ch166-ex02">

**166.2** 在原点，关系 $za+wb=0$ 给 $a(z,0)=0$，故 $a=wh$ 后由整环性得 $b=-zh$。在其他点，至少一个坐标不为零并在其邻域可逆，也能唯一写成同一形式：$w\ne0$ 时取 $h=a/w$，$z\ne0$ 时取 $h=-b/z$。因此核层由列 $(w,-z)^{\mathsf T}$ 生成，该列的乘法从 $\mathcal O$ 单射（在每个芽环中至少有一个坐标芽非零）。所以有层正合列
$$
 0\longrightarrow\mathcal O\xrightarrow{(w,-z)^{\mathsf T}}
    \mathcal O^2\xrightarrow{(z,w)}(z,w)\longrightarrow0.
$$
后一个箭头是生成理想层的满射。这给出了理想层的有限展示。

</div>

<div data-mb-solution="ch166-ex03-answer" data-mb-for="ch166-ex03">

**166.3** $\mathcal O_U^r\to\mathcal F|_U$ 在芽处满射，所以 $T(e_j)$ 在所指定点 $x$ 的芽均可提升为 $\mathcal O_{U,x}^r$ 元素。选这些芽的局部代表，有限多个邻域取交并根据芽相等再缩小，就可同时提升全部 $T(e_j)$；这些列组成矩阵 $L$。在每个此邻域的点处，$b\in\mathcal O^s$ 的芽属于 $\ker T$ 当且仅当 $L b$ 在 $\mathcal F$ 中的像为零，而由 (166.3) 的正合性，这等价于 $L b=A c$ 对某芽 $c$ 成立。故 $\ker T$ 恰是 $\ker(L,-A)$ 的第一坐标投影像层，这是 (166.4)。

</div>

<div data-mb-solution="ch166-ex04-answer" data-mb-for="ch166-ex04">

**166.4** 在原点，商箭头 $\mathbb C\{z\}/(z^3)\to\mathbb C\{z\}/(z^2)$ 把 $a+bz+cz^2$ 送至 $a+bz$，故核为 $(z^2)/(z^3)$，由 $z^2$ 的类生成，按乘法被 $z$ 消去，是同构于 $\mathbb C$ 的芽模。所有非原点处两个商芽均为零，所以核层支撑为原点。$Q_2,Q_3$ 都是主理想商的相干层，由定理 166.2 核层相干；也可由原点邻域上的展示 $\mathcal O\xrightarrow{z}\mathcal O\to(z^2)/(z^3)\to0$ 直接看出。

</div>

<div data-mb-solution="ch166-ex05-answer" data-mb-for="ch166-ex05">

**166.5** $\mathcal O_X$ 和 $\mathcal O(E)$ 都相干，故同态 $f\mapsto fs$ 的像层和余核层由定理 166.2 相干。若 $s(x)\ne0$ 对所有 $x$ 成立，在任一局部框架中，指定点附近至少有 $s$ 的一个分量处处不为零。以 $s$ 替换这一分量所对应的基向量，其余基保持，所得矩阵行列式（至多差一个符号）就是这个不为零的分量，故为局部全纯框架。像层在该框架只占第一个自由分量，余核同构于 $\mathcal O^{r-1}$（$r$ 为 $E$ 的秩），于是局部自由。

</div>

[返回第一百六十六章习题](166_coherent_analytic_sheaves_and_local_presentations.md#习题)

## 第一百六十七章

<div data-mb-solution="ch167-ex01-answer" data-mb-for="ch167-ex01">

**167.1** 对任一点 $x\in K$，由相干性选出有限个芽生成元，每个由 Cartan A 可写为有限个全局截面芽的线性组合；取所有这些全局截面的有限并，使它们在 $x$ 生成。由第 166 章，其生成映射的余核相干；余核在 $x$ 的芽为零，并局部有限生成，所以指定点附近可令有限个余核生成截面同时为零，即余核在某邻域上为零。这说明所选全局截面在那里每个芽都生成。由紧性取有限个这样的邻域覆盖 $K$，将各邻域所选全局截面的列表取并，即得所求有限列表。

</div>

<div data-mb-solution="ch167-ex02-answer" data-mb-for="ch167-ex02">

**167.2** 由 (167.1)，$\Gamma(X,\mathcal E)\to\Gamma(X,\mathcal F)$ 的像等于连接映射 $\partial:\Gamma(X,\mathcal F)\to H^1(X,\mathcal K)$ 的核。若 $H^1(X,\mathcal K)=0$，则这个核是全部 $\Gamma(X,\mathcal F)$，故映射满射，所有全局 $\mathcal F$ 截面可提升。Cartan B 给该消失性的条件是 $X$ 为 Stein 流形且 $\mathcal K$ 为相干解析层；例如 $\mathcal E,\mathcal F$ 相干而 $\mathcal K$ 为所给映射的核时，由第 166 章的核相干性保证后一项条件。

</div>

<div data-mb-solution="ch167-ex03-answer" data-mb-for="ch167-ex03">

**167.3** 无公共零点意味着在每个点附近至少一个 $f_j$ 是全纯单位，故对应理想层是 $\mathcal O_D$。得到正合列
$$
 0\longrightarrow\mathcal K\longrightarrow\mathcal O_D^m
        \xrightarrow{(f_1,\ldots,f_m)}\mathcal O_D\longrightarrow0 .
$$
$\mathcal K$ 相干，由 $D$ 拟凸因而 Stein，Cartan B 和定理 167.1 使全局截面映射满射。提升截面 $1$ 就得到全纯系数 $g_j$ 使 $\sum f_jg_j=1$。若有公共零点 $x$，此等式在 $x$ 的值左侧必为零，右侧却是 $1$；此时理想层在该点的芽是真理想，不能将 $1$ 作为其全局截面提升。

</div>

<div data-mb-solution="ch167-ex04-answer" data-mb-for="ch167-ex04">

**167.4** 取 $\mathcal I=(\sin^2(\pi z))$ 和 $\mathcal Q=\mathcal O_{\mathbb C}/\mathcal I$。在整数 $j$ 附近的理想等于 $((z-j)^2)$；令局部商截面由 $(-1)^j+j^2(z-j)$ 代表。在每个整数的互不相交小圆盘上这样定义，非整数点处为零商截面；交集上商层为零，所以给出全局商截面。$\mathcal I$ 相干且 $\mathbb C$ 是 Stein，Cartan B 使 $\Gamma(\mathbb C,\mathcal O)\to\Gamma(\mathbb C,\mathcal Q)$ 满射，因此有整函数 $F$ 提升该截面，即 $F(j)=(-1)^j,\ F'(j)=j^2$。这里赋值只需在每个点的小邻域由一个多项式代表，无需多个远离点的系数具有统一大小界，Cartan B 也没有附加有界性假设。 在本题特定的数据下还可直接核对显式整函数 $F(z)=\cos(\pi z)+z^2\sin(2\pi z)/(2\pi)$ 满足两条插值条件：正弦项在整数处为零，而其导数在那里恰是 $j^2$。

</div>

<div data-mb-solution="ch167-ex05-answer" data-mb-for="ch167-ex05">

**167.5** 点列仅向边界点 $1$ 聚集，因而在圆盘内闭且离散。定义理想层 $\mathcal I$ 为局部在所有这些点取零的全纯函数：在远离点列的小邻域内，它为 $\mathcal O$；在只含 $a_j$ 的小邻域内，它由 $z-a_j$ 生成（由局部一元 Taylor 除法）。故它局部主生成，相干。$\mathcal Q=\mathcal O_{\mathbb D}/\mathcal I$ 在点列外为零，在 $a_j$ 处的芽由函数值确定。取两两不相交小圆盘，在各圆盘选常值 $j$ 表示其商截面，并在点列补集用零截面，交集兼容，得全局商截面。由定理 167.1，圆盘是 Stein，商截面可提升为某全纯函数 $F$，即 $F(a_j)=j$。若 $F$ 有界，则 $|F(a_j)|$ 对所有 $j$ 应有统一上界，与 $j\to\infty$ 矛盾。

</div>

[返回第一百六十七章习题](167_cartan_theorems_and_global_analytic_interpolation.md#习题)

## 第一百六十八章

<div data-mb-solution="ch168-ex01-answer" data-mb-for="ch168-ex01">

**168.1** 选局部全纯框架，把 $p$ 写成 $b$ 行矩阵（$b$ 为目标秩）。在给定点由于满射，存在 $b$ 个列组成的方阵 $M$ 行列式非零；由连续性在小邻域内仍非零。对目标向量 $v$，令选定列的坐标是 $M^{-1}v$，其他坐标为零，就给出全纯右逆 $s$，因为 $p(s(v))=v$。任意 $e\in E$ 可以唯一分解为 $(e-s(p(e)))+s(p(e))$，第一项在核丛，且第二项处于右逆的像；若两个项的和为零，施加 $p$ 先得到第二项的参数为零，再得第一项为零。故相应局部直和映射全纯且逐点可逆，逆也全纯。

</div>

<div data-mb-solution="ch168-ex02-answer" data-mb-for="ch168-ex02">

**168.2** 因 $p(s_k-s_j)=0$，存在唯一的全纯 $c_{jk}$ 使 $i c_{jk}=s_k-s_j$，局部全纯性由子丛和像间的全纯同构保证。在三重交集上
$$
 i(c_{jk}+c_{k\ell}+c_{\ell j})=(s_k-s_j)+(s_\ell-s_k)+(s_j-s_\ell)=0.
$$
由 $i$ 单射得余循环条件。若存在全纯 $t_j$ 使 $c_{jk}=t_k-t_j$，将局部分裂修正为 $s'_j=s_j-i t_j$，有 $s'_k-s'_j=i(c_{jk}-t_k+t_j)=0$，所以它们可由层公理拼成全局全纯同态 $s'$，且每个 $p s'_j=I$，故 $p s'=I$。

</div>

<div data-mb-solution="ch168-ex03-answer" data-mb-for="ch168-ex03">

**168.3** 令 $A=\ker p$，因满射丛矩阵有局部右逆，核是全纯子丛。取全纯截面层短正合列
$$
 0\to\mathcal O(\operatorname{Hom}(B,A))
 \to\mathcal O(\operatorname{Hom}(B,E))
 \to\mathcal O(\operatorname{End}B)\to0.
$$
它们局部自由而相干；右端在芽处满射由局部右逆保证，核由 $p$ 的核丛保证。Cartan B 在 Stein 上给第一项的 $H^1=0$，故由长正合列全局截面映射到 $\mathcal O(\operatorname{End}B)$ 的全局截面满射。所以恒等截面 $I_B$ 有全局提升 $s$，即 $ps=I_B$，所得 $s$ 为全纯右逆。

</div>

<div data-mb-solution="ch168-ex04-answer" data-mb-for="ch168-ex04">

**168.4** 若该列分裂，就有一个非零全纯丛同态 $s:\mathcal O(1)\to\mathcal O^{\oplus2}$ 作右逆。但此同态由两个 $\mathcal O(-1)$ 的全局全纯截面组成，而 $H^0(\mathbb P^1,\mathcal O(-1))=0$（第 55 章），所以 $s$ 必为零，这与 $ps=I$ 矛盾。因此不全纯分裂，尽管按第 168.1 节总有局部全纯分裂和全局光滑分裂。

</div>

<div data-mb-solution="ch168-ex05-answer" data-mb-for="ch168-ex05">

**168.5** 对任意分裂 $s$，差 $s-s_0$ 被 $p$ 消去，故有唯一的全纯 $t:B\to A$ 使 $s=s_0+i t$。反过来每个这样的 $t$ 都满足 $p(s_0+i t)=I$，所以全部分裂是由 $H^0(X,\operatorname{Hom}(B,A))$ 作平移的仿射空间。所给射影直线情形中 $\operatorname{Hom}(B,A)=\mathcal O(3-1)=\mathcal O(2)$，由全局截面维数公式为 $3$；因此这一仿射空间复维数为 $3$。

</div>

[返回第一百六十八章习题](168_holomorphic_vector_bundle_extensions_and_stein_splitting.md#习题)

## 第一百六十九章

<div data-mb-solution="ch169-ex01-answer" data-mb-for="ch169-ex01">

**169.1** 对光滑标量函数 $f$，
$$
 \bar\partial_E(s(fb))-s(\bar\partial_B(fb))
 =(\bar\partial f)s(b)+f\bar\partial_E s(b)
    -(\bar\partial f)s(b)-f s(\bar\partial_B b)
 =f i(\eta(b)).
$$
由 $i$ 单射，得 $\eta(fb)=f\eta(b)$，故为 Hom 值形式。若 $s'=s+it$，右侧变化为 $\bar\partial_E(it(b))-it(\bar\partial_B b)$。$i$ 全纯，故这是 $i(\bar\partial_A(t(b))-t(\bar\partial_B b))=i((\bar\partial_{\operatorname{Hom}}t)(b))$，于是 $\eta'=\eta+\bar\partial_{\operatorname{Hom}}t$。

</div>

<div data-mb-solution="ch169-ex02-answer" data-mb-for="ch169-ex02">

**169.2** 在两端全纯局部框架中，$D_\eta(a,b)=(\bar\partial a+\eta b,\bar\partial b)$。计算
$$
 D_{\eta'}(a-tb,b)
 =(\bar\partial a-(\bar\partial t)b-t\bar\partial b+\eta'b,\bar\partial b)
 =(\bar\partial a+\eta b-t\bar\partial b,\bar\partial b)
 =\Phi D_\eta(a,b).
$$
所以在相应全纯框架中 $\Phi$ 的矩阵满足通常的全纯条件；它光滑可逆且逆同样交换算子，故是全纯同构。它将 $(a,0)$ 固定，第二分量仍为 $b$，所以和两端的嵌入、投影相容，保持固定端丛恒等。

</div>

<div data-mb-solution="ch169-ex03-answer" data-mb-for="ch169-ex03">

**169.3** $\operatorname{Hom}(B,A)=\mathcal O(-2-2)=\mathcal O(-4)$，因此扩张类空间同构于此丛的 $H^{0,1}$，由 (169.4) 维数为 $4-1=3$。取交集坐标 $z=Z_1/Z_0$，用 $U_0$ 的 $\mathcal O(-4)$ 框架表示，基为 $z^{-1},z^{-2},z^{-3}$ 的 Čech 类，因为非负项来自 $U_0$，指数 $\le-4$ 的项来自 $U_1$，正好不能产生中间三个负指数项。

</div>

<div data-mb-solution="ch169-ex04-answer" data-mb-for="ch169-ex04">

**169.4** 在两个图上 $\sigma_1=z^{-1}\sigma_0,\ \tau_1=z\tau_0$，所以 $\det(\sigma_1,v)\tau_1=\det(\sigma_0,v)\tau_0$，商映射一致。$\det((1,z),(0,1))=1$、$\det((w,1),(-1,0))=1$，故给定的两个提升确为右逆。因 $\tau_0=z^{-1}\tau_1$，
$$
 (s_1-s_0)(\tau_0)=(-z^{-1},0)-(0,1)
 =(-z^{-1},-1)=-z^{-1}\sigma_0.
$$
所以差代表的系数为 $-z^{-1}$。Hom 丛是 $\mathcal O(-2)$，其余边界在 $U_0$ 框架下只能包含指数 $\ge0$ 或 $\le-2$ 的 Laurent 项，不可能有非零的 $z^{-1}$ 项；故代表非零，不是余边界。

</div>

<div data-mb-solution="ch169-ex05-answer" data-mb-for="ch169-ex05">

**169.5** 第一组的 Hom 丛为 $\mathcal O(2-3)=\mathcal O(-1)$，故由 (169.4) 扩张类空间维数为零，每个扩张分裂；并且 $H^0(\mathbb P^1,\mathcal O(-1))=0$，所以分裂唯一（仿射维数为零）。第二组的 Hom 丛为 $\mathcal O(-3)$，$H^1$ 维数为 $2$，故存在非分裂扩张，例如任一非零类均给出这样的扩张。若给定扩张已分裂，其全部分裂由 $H^0(\mathbb P^1,\mathcal O(-3))=0$ 平移，仍是唯一分裂（仿射维数为零）。因此扩张类空间的维数与分裂集合（如果非空）的维数是不同的概念。

</div>

[返回第一百六十九章习题](169_dolbeault_extension_classes_and_projective_line_examples.md#习题)

## 第一百七十章

<div data-mb-solution="ch170-ex01-answer" data-mb-for="ch170-ex01">

**170.1** 若适当，对每个 $0<R<1$ 目标闭圆盘 $\{|w|\le R\}$ 紧，其逆像在原域紧，因而包含在某个 $|z|\le r_R<1$（逆像空时可任选内部半径）。故 $|z|>r_R$ 时必有 $|F(z)|>R$，而 $|F(z)|<1$，于是 $|z|\to1$ 时模长趋于一。反过来，若该极限成立，对任意紧集 $K\subset\mathbb D$，取 $R<1$ 使 $K\subset\{|w|\le R\}$，则逆像包含在某个 $|z|\le r<1$ 中；它由于 $K$ 闭、$F$ 连续为圆盘内闭集，故在这个紧圆盘内闭，因而紧。于是适当。

</div>

<div data-mb-solution="ch170-ex02-answer" data-mb-for="ch170-ex02">

**170.2** 分子差可直接展开：
$$
 |1-\bar a z|^2-|z-a|^2
   =1-|a|^2-|z|^2+|a|^2|z|^2=(1-|a|^2)(1-|z|^2).
$$
除以 $|1-\bar a z|^2$ 给 (170.3)，故 $b_a$ 把开圆盘映入开圆盘。由商法则
$$
 b_a'(z)=\frac{1-|a|^2}{(1-\bar a z)^2};
$$
从 $w=(z-a)/(1-\bar a z)$ 解得逆映射 $z=(w+a)/(1+\bar a w)=b_{-a}(w)$。同一恒等式也使此逆映射把圆盘映入圆盘，所以 $b_a$ 为全纯自同构。

</div>

<div data-mb-solution="ch170-ex03-answer" data-mb-for="ch170-ex03">

**170.3** 此乘积含一个因子 $b_0=z$ 及两个重复的 $b_a$，故覆盖次数 $d=3$，零点 $0$ 的消失阶为一、零点 $a$ 的消失阶为二（由于 $a\ne0$ 两点不同）。由定理 170.2，$F'$ 零点按重数计为 $d-1=2$。简单零点 $z=0$ 处 $F'(0)=b_a(0)^2=a^2\ne0$，不是临界点；二重零点 $a$ 处 $F'$ 消失阶恰为一，所以它是简单临界点。剩余一个临界点重数必在圆盘内，且不同于这两个点。

</div>

<div data-mb-solution="ch170-ex04-answer" data-mb-for="ch170-ex04">

**170.4** 由 (170.6)，圆周上 $F'(z)$ 是 $F(z)/z$ 乘严格正的实函数，故无临界点。正实因子的绕数为零，而 $F(z)$ 沿圆周的绕数由辩值原理为其零点重数之和 $d$；$z$ 的绕数为一。乘除相应闭曲线绕数相加减，故 $F'$ 的绕数为 $d-1$。$F'$ 在闭圆盘邻域全纯且圆周无零，因此辩值原理还给圆盘内零点总重数恰为 $d-1$。

</div>

<div data-mb-solution="ch170-ex05-answer" data-mb-for="ch170-ex05">

**170.5** 由于 $a$ 为实数，$F(z)=(z^2-az)/(1-az)$。求导得
$$
 F'(z)=\frac{(2z-a)(1-az)+a(z^2-az)}{(1-az)^2}
 =\frac{-az^2+2z-a}{(1-az)^2}.
$$
分子零点是 $(1\pm\sqrt{1-a^2})/a$，相异且相乘等于一。小根为 $a/(1+\sqrt{1-a^2})\in(0,1)$，大根为小根倒数，严格大于一；二者均非分母的零点（例如代入 $z=1/a$ 到分子得 $(1-a^2)/a\ne0$）。故圆盘内恰有一个简单临界点，吻合 $d-1=1$。

</div>

[返回第一百七十章习题](170_proper_disk_maps_and_blaschke_branching.md#习题)

## 第一百七十一章

<div data-mb-solution="ch171-ex01-answer" data-mb-for="ch171-ex01">

**171.1** 先用适当性功能：每个 $|w|\le R<1$ 的目标闭球紧，原像包含于某个 $|z|\le r_R<1$，所以 $|z|\to1$ 时 $|F(z)|\to1$。若 $F$ 连续延拓到闭球，对每个单位向量 $\zeta$ 沿 $z=r\zeta$ 取极限，就有 $|F(\zeta)|=1$。反过来，假设球面模恒为 $1$，若 (171.1) 失败，则有 $z_j$ 满足 $|z_j|\to1$ 而 $|F(z_j)|\le R<1$；取闭球收敛子列得到球面点 $\zeta$，由连续性 $|F(\zeta)|\le R$，矛盾。因此 (171.1) 成立，任意紧集的原像均被限制在紧内部球内且闭，故适当。

</div>

<div data-mb-solution="ch171-ex02-answer" data-mb-for="ch171-ex02">

**171.2** 三次多重指标为 $(3,0),(2,1),(1,2),(0,3)$，由 (171.7) 取
$$
 F(z_1,z_2)=(z_1^3,\sqrt3\,z_1^2z_2,\sqrt3\,z_1z_2^2,z_2^3).
$$
平方模长为 $|z_1|^6+3|z_1|^4|z_2|^2+3|z_1|^2|z_2|^4+|z_2|^6=(|z_1|^2+|z_2|^2)^3$。所以在球内 $|F|=|z|^3<1$，球面 $|F|=1$，由 (171.1) 适当。

</div>

<div data-mb-solution="ch171-ex03-answer" data-mb-for="ch171-ex03">

**171.3** 二次单项式共 $\binom{3+2-1}{2}=6$ 个，由 (171.6)，$N\ge6$。可取
$$
 V_2(z)=(z_1^2,z_2^2,z_3^2,\sqrt2\,z_1z_2,\sqrt2\,z_1z_3,\sqrt2\,z_2z_3),
$$
其平方模为 $(|z_1|^2+|z_2|^2+|z_3|^2)^2$，所以 $N=6$ 可达。若 $N=6$，则按 (171.5)，全部六个系数向量除以相应的标准单项式权重后为 $\mathbb C^6$ 的一组标准正交基，故任意这样的适当二次齐次映射均为 $V_2$ 复合某个目标酉线性变换。

</div>

<div data-mb-solution="ch171-ex04-answer" data-mb-for="ch171-ex04">

**171.4** 齐次适当性等价于
$$
 |a|^2|z_1|^4+|b|^2|z_1|^2|z_2|^2+|c|^2|z_2|^4
   =|z_1|^4+2|z_1|^2|z_2|^2+|z_2|^4
$$
对所有 $z_1,z_2$ 成立。比较系数，即 $|a|=|c|=1,\ |b|=\sqrt2$，也是充分条件。没有进一步相位条件，因为三个系数向量沿不同的目标坐标轴，天然正交；每个分量乘任意模为一的相位不改变整个范数。

</div>

<div data-mb-solution="ch171-ex05-answer" data-mb-for="ch171-ex05">

**171.5** 用 $|z|^2=|z'|^2+|z_n|^2$，
$$
 |W|^2=|z'|^2+|z_n|^2|z'|^2+|z_n|^4
       =|z'|^2+|z_n|^2|z|^2.
$$
减去一并整理得到 $1-|W|^2=(1-|z|^2)(1+|z_n|^2)$，所以适当。任取 $t\in\mathbb C$ 满足 $0<|t|<1$，两点 $(0,\ldots,0,t)$ 与 $(0,\ldots,0,-t)$ 不同，而 $W$ 的所有分量除末项外均为零，末项同为 $t^2$。故它不单射；此时目标维数 $2n-1$ 严格大于 $n$（$n\ge2$），不满足 Alexander 同维定理的假设，因此并不矛盾。

</div>

[返回第一百七十一章习题](171_proper_ball_maps_and_homogeneous_rank_rigidity.md#习题)

## 第一百七十二章

<div data-mb-solution="ch172-ex01-answer" data-mb-for="ch172-ex01">

**172.1** 用微积分基本定理，
$$
 q(\xi,t)=q(\xi,0)+\int_0^t\partial_tq(\xi,u)\,du
         =t\int_0^1\partial_tq(\xi,st)\,ds.
$$
定义 $h(\xi,t)$ 为最后的积分项。因为 $q$ 为 $C^3$，$\partial_tq$ 为 $C^2$，且积分参数在紧区间上，所以通过积分号求导可知 $h$ 为 $C^2$；代入 $t=0$ 得 $h(\xi,0)=\partial_tq(\xi,0)$。

</div>

<div data-mb-solution="ch172-ex02-answer" data-mb-for="ch172-ex02">

**172.2** 逐坐标乘积法则为
$$
 (h\rho)_{z_j\bar z_k}=h\rho_{z_j\bar z_k}
   +\rho h_{z_j\bar z_k}+h_{z_j}\rho_{\bar z_k}
   +\rho_{z_j}h_{\bar z_k}.
$$
乘 $v_j\bar v_k$ 并求和，前两项得 $h\mathcal L_\rho+\rho\mathcal L_h$，后两项得 $\partial h(v)\overline{\partial\rho(v)}+\partial\rho(v)\overline{\partial h(v)}$。边界上 $\rho=0$，复切向量满足 $\partial\rho(v)=0$，所以除第一项外均消失。因 $F$ 全纯，(172.4) 的复混合链式法则又把 $\mathcal L_{\rho'\circ F}(x;v)$ 写为 $\mathcal L_{\rho'}(F(x);F'(x)v)$，故得到 (172.5)。

</div>

<div data-mb-solution="ch172-ex03-answer" data-mb-for="ch172-ex03">

**172.3** 对任意单位向量 $\zeta\in\mathbb C^n$、$u\in\mathbb C^N$，标量函数 $\lambda\mapsto\langle F(\lambda\zeta),u\rangle$ 全纯且模小于一，在零点为零。由一元 Schwarz 引理其模至多 $|\lambda|$，取全部单位 $u$ 上确界得 $|F(\lambda\zeta)|\le|\lambda|$，即原结论。于是球内 $1-|F(z)|^2\ge1-|z|^2$，比例 $h=(1-|F(z)|^2)/(1-|z|^2)\ge1$；若边界比例连续存在，向边界取极限即得 $h\ge1$。

</div>

<div data-mb-solution="ch172-ex04-answer" data-mb-for="ch172-ex04">

**172.4** 球自同构满足
$$
 1-|\Phi_a(z)|^2=\frac{(1-|a|^2)(1-|z|^2)}{|1-\langle z,a\rangle|^2}.
$$
所以边界上的比例为 $h(x)=(1-|a|^2)/|1-\langle x,a\rangle|^2$。因为 $|1-\langle x,a\rangle|\le1+|a|$，得 $h(x)\ge(1-|a|^2)/(1+|a|)^2=(1-|a|)/(1+|a|)$。本例 $F(0)=a$，这正是 (172.6) 的下界，当 $a\ne0$ 时取 $x=-a/|a|$ 达到等号（$a=0$ 时处处达到）。

</div>

<div data-mb-solution="ch172-ex05-answer" data-mb-for="ch172-ex05">

**172.5** 由 $|V_d(z)|^2=|z|^{2d}$，
$$
 \frac{1-|V_d(z)|^2}{1-|z|^2}
 =\frac{1-(|z|^2)^d}{1-|z|^2}
 =\sum_{k=0}^{d-1}|z|^{2k}.
$$
故向球面取极限得到 $h=d$。对 $|x|=1,\ \langle v,x\rangle=0$，(172.7) 给 $|V_d'(x)v|^2=d|v|^2$，即 $|V_d'(x)v|=\sqrt d\,|v|$。虽然映射本身为 $d$ 次齐次函数，但复切微分的放大因子是 $\sqrt d$，不是 $d$。

</div>

[返回第一百七十二章习题](172_boundary_levi_pullback_and_cr_transversality.md#习题)

## 第一百七十三章

<div data-mb-solution="ch173-ex01-answer" data-mb-for="ch173-ex01">

**173.1** 在球壳 $r<|z|<1$ 上，$1/g$ 全纯。因 $n\ge2$，由 Hartogs 紧孔延拓定理（取单位球及其中紧闭球 $|z|\le r$，其补集连通），得到全球全纯函数 $G$，在球壳上等于 $1/g$。于是 $gG-1$ 全球全纯且在球壳为零，由恒等定理 $gG=1$ 在全球成立。若 $g$ 在某点为零便与等式矛盾，所以无零。一元反例取 $g(z)=z$，它在任意 $0<r<1$ 的圆环 $r<|z|<1$ 无零，但圆盘内有零点 $0$；其倒数不能在原点全纯延拓。

</div>

<div data-mb-solution="ch173-ex02-answer" data-mb-for="ch173-ex02">

**173.2** 由适当性及延拓连续性，$F$ 把球面送进球面。第 172.3 节的 (172.6) 给定义函数比例 $h(x)\ge(1-|F(0)|)/(1+|F(0)|)>0$。球边界严格拟凸，由定理 172.1 复微分 $F'(x)$ 单射；同维故行列式非零。若没有内部球壳上的无零性质，则可选 $z_j$ 使 $|z_j|\to1$ 且 $J_F(z_j)=0$。由闭球紧性有子列收敛至球面一点 $x$，$J_F$ 连续至球面所以 $J_F(x)=0$，与前面矛盾。因此存在 $r<1$ 使 $J_F$ 在 $r<|z|\le1$ 无零。

</div>

<div data-mb-solution="ch173-ex03-answer" data-mb-for="ch173-ex03">

**173.3** 取基点 $y_0\in Y$ 和原像点 $x_0$。每个 $y$ 由一条连接 $y_0,y$ 的道路到达，给道路从 $x_0$ 出发的唯一提升，其终点记为 $s(y)$。由单连通性，任意两条这样的道路相对端点同伦；覆盖的同伦提升保持初点，端点沿同伦落在同一离散纤维上且连续，故端点不变。所以 $s(y)$ 与所选道路无关。若任取 $x\in X$，以一条连接 $x_0,x$ 的原空间道路的像作为从 $y_0$ 到 $p(x)$ 的道路，由唯一提升知此道路的提升终点就是 $x$，即 $s(p(x))=x$。所以 $p$ 既满射又单射，覆盖次数只能为一。

</div>

<div data-mb-solution="ch173-ex04-answer" data-mb-for="ch173-ex04">

**173.4** 若目标紧集 $K$ 在圆环 $r^m<|w|<1$ 内，则存在 $r^m<R_1\le R_2<1$ 使 $K$ 包含于 $R_1\le |w|\le R_2$。其原像包含于 $R_1^{1/m}\le|z|\le R_2^{1/m}$，在这紧子圆环中为闭集合，故紧，映射适当。导数为 $m z^{m-1}$，在原圆环中无零；目标任意非零点有 $m$ 个互异的 $m$ 次根，都满足 $r<|z|<1$。当 $m\ge2$ 时不单射，当然非双全纯映射。目标圆环不单连通，故这里的多层无分支覆盖并不违反无分支覆盖到单连通域只能一次的结论。

</div>

<div data-mb-solution="ch173-ex05-answer" data-mb-for="ch173-ex05">

**173.5** 多项式映射定义于整个 $\mathbb C^n$，所以满足定理 173.1 所要求的闭球邻域 $C^3$ 延拓。假设其从球适当地映到同维球，且 $n\ge2$，定理直接给双全纯性。若再有 $F(0)=0$，第 18 章的固定原点球自同构分类给某酉线性变换 $U$ 使 $F(z)=Uz$；也可由对 $F$ 和 $F^{-1}$ 使用 Schwarz 引理得到 $|F(z)|=|z|$，再由等号情况推出酉线性。这一结论没有预先要求多项式齐次，是比第 171.3 节齐次情形更一般的证明。

</div>

[返回第一百七十三章习题](173_smooth_proper_ball_selfmap_rigidity_via_hartogs.md#习题)

## 第一百七十四章

<div data-mb-solution="ch174-ex01-answer" data-mb-for="ch174-ex01">

**174.1** 若 $\gamma(t)-p=t^k v+O(t^{k+1})$、$v\ne0$，则 $\gamma(t^q)-p=t^{qk}v+O(t^{q(k+1)})$，故曲线消失阶乘 $q$。若 $\rho\circ\gamma$ 的首个非零齐次部分是 $\sum_{a+b=l}c_{ab}t^a\bar t^b$，替换 $t^q$ 后变为 $\sum_{a+b=l}c_{ab}t^{qa}\bar t^{qb}$，仍非零且总次数 $ql$，高次项的替换不会影响它。若原函数的 Taylor 阶无限，替换后依然平坦。故分子分母均乘 $q$，比例不变。

</div>

<div data-mb-solution="ch174-ex02-answer" data-mb-for="ch174-ex02">

**174.2** 若 $\partial\rho_p(v)\ne0$，一次 Taylor 项 $2\operatorname{Re}(t^k\partial\rho_p(v))$ 非零，总次数恰为 $k$，故比例为一。若 $v$ 非零复切，线性项为零，二阶 Taylor 中 $t^k\bar t^k$ 的系数为 $\mathcal L_\rho(p;v)>0$，纯二次项只含 $t^{2k}$ 或 $\bar t^{2k}$，它们作为实多项式的复单项式与混合项线性无关，不会抵消之。三阶及更高项总次数至少为 $3k$，故此时消失阶正好 $2k$，比例为二。

</div>

<div data-mb-solution="ch174-ex03-answer" data-mb-for="ch174-ex03">

**174.3** 此模型 $m_1=2,m_2=3$，由 (174.4) 得一型 $2\cdot3=6$。原点复切空间为 $w$ 分量为零的两维空间，而 (174.3) 的两个系数在原点均为零，故复切 Levi 秩为 $0$。给定曲线的消失阶为 $\min(2,3,7)=2$。复合得到
$$
 -\operatorname{Im}t^7+|t|^8+|t|^{18},
$$
其首个非零项为总次数 $7$ 的纯调和项，所以归一化比例为 $7/2$，小于模型最大值 $6$。

</div>

<div data-mb-solution="ch174-ex04-answer" data-mb-for="ch174-ex04">

**174.4** 两者的最大指数参数都是 $3$，所以其 D'Angelo 一型均为 $6$。第一模型的复切 Levi 形式在原点为 $|v_1|^2$，秩为一；第二模型的两项在原点均为零，秩为零。若存在把指定边界点对应的局部双全纯变换，它会在复切上诱导可逆线性变换，并由 (172.5) 将 Levi 形式乘非零实比例（局部定义函数的比例在边界非零）；因此 Levi 秩必须保持。这两者秩不同，故不能局部双全纯等价，尽管类型数相同。

</div>

<div data-mb-solution="ch174-ex05-answer" data-mb-for="ch174-ex05">

**174.5** 写 $u=|z|^2$，则 $\partial_z\psi(u)=\psi'(u)\bar z$，再对 $\bar z$ 求导得 $\psi'(u)+u\psi''(u)$。对 $u>0$，$\psi'(u)=e^{-1/u}u^{-2}$，$\psi''(u)=e^{-1/u}(u^{-4}-2u^{-3})$，故所求为 $e^{-1/u}(u^{-3}-u^{-2})$，在 $0<u\le1$ 非负，原点由平坦光滑性取零。曲线 $(t,0)$ 使 $\rho$ 复合为 $e^{-1/|t|^2}$，全部 Taylor 系数为零，分子无限阶，而曲线消失阶为一，所以 (174.1) 的上确界为 $+\infty$。

</div>

[返回第一百七十四章习题](174_dangelo_type_and_polynomial_boundary_models.md#习题)

## 第一百七十五章

<div data-mb-solution="ch175-ex01-answer" data-mb-for="ch175-ex01">

**175.1** (175.3) 的复导数矩阵是对角阵，其行列式为 $s^{1+\sigma/2}$，故实 Jacobian 为 $s^{2+\sigma}$。同时 $R(D_s)=sR$，权重再贡献 $s^\alpha$，合并得到 $s^{2+\sigma+\alpha}=s^p$。据此 $U_sf=s^{p/2}f\circ D_s$ 满射等距（逆为 $U_{1/s}$），故
$$
 \begin{aligned}
 K_\alpha^S(x,x)
 &=\sup_{\|f\|\le1}|U_sf(x)|^2\\
 &=s^p\sup_{\|f\|\le1}|f(D_sx)|^2
 =s^pK_\alpha^S(D_sx,D_sx).
 \end{aligned}
$$
取 $x=(0,i)$、$s=t>0$，得 (175.5)。

</div>

<div data-mb-solution="ch175-ex02-answer" data-mb-for="ch175-ex02">

**175.2** (175.6) 给 $1-|\eta|^2=(|w+i|^2-|w-i|^2)/|w+i|^2=4\operatorname{Im}w/|w+i|^2$，又 $|\zeta_j|^{2m_j}=4|z_j|^{2m_j}/|w+i|^2$。故两式相减即为 (175.7)。逆公式
$$
 w=i(1+\eta)/(1-\eta),\qquad z_j=2^{-1/m_j}(w+i)^{1/m_j}\zeta_j
$$
合法，因为 $|\eta|<1$ 使 $w$ 位于上半平面，且 (175.7) 的反向代数关系由 $\delta_E>0$ 保证 $R>0$。代入 $(z,w)=(0,i)$ 得 $\eta=\zeta=0$。在该处 $\partial\zeta_j/\partial z_j=2^{1/m_j}/(2i)^{1/m_j}$ 具有模一，$\partial_w\eta=2i/(2i)^2$ 具有模 $1/2$，导数行列式的其余非对角项不影响乘积，故 $|J_C(0,i)|^2=1/4$。

</div>

<div data-mb-solution="ch175-ex03-answer" data-mb-for="ch175-ex03">

**175.3** 固定 $|\zeta|=r<1$，$\eta$ 的允许圆盘半径为 $\sqrt{1-r^4}$，面积为 $\pi(1-r^4)$。故
$$
 \operatorname{Vol}(E)=2\pi^2\int_0^1 r(1-r^4)\,dr
   =2\pi^2(1/2-1/6)=2\pi^2/3 .
$$
由 (175.10)、(175.11) 源域在 $(0,i)$ 处的核对角值为 $1/(4\operatorname{Vol}(E))=3/(8\pi^2)$。又 $\sigma=1/2,\ p=5/2$，所以 (175.5) 给
$$
 K_0^S((0,it),(0,it))=\frac3{8\pi^2}t^{-5/2}.
$$

</div>

<div data-mb-solution="ch175-ex04-answer" data-mb-for="ch175-ex04">

**175.4** 此时 $d=2,\ \sigma=1/2+1/3=5/6,\ \alpha=1$，故 $p=2+1+5/6=23/6$。代入 (175.13) 得
$$
 K_1^S((0,it),(0,it))=
 \frac{\Gamma(23/6)}
       {4\pi^3\Gamma(2)\Gamma(3/2)\Gamma(4/3)}\,t^{-23/6}.
$$
其中 $\Gamma(2)=1$，其余 Gamma 参数来自两个切向尺度 $s^{1/4}$、$s^{1/6}$，没有把最退化的一个方向的指数复制到其他方向。

</div>

<div data-mb-solution="ch175-ex05-answer" data-mb-for="ch175-ex05">

**175.5** 对 $(1,3)$ 有 $\sigma=1+1/3=4/3$，无权 $p=2+4/3=10/3$；对 $(2,3)$ 有 $\sigma=1/2+1/3=5/6$，无权 $p=2+5/6=17/6$。两者的 D'Angelo 一型按 (174.4) 都为 $6$，但核增长 $t^{-10/3}$ 与 $t^{-17/6}$ 的指数不同。这说明一型数记录最高的曲线接触阶，而在此类模型中 Bergman 核的对角幂律同时计入每个切坐标的尺度，不由一个最大值决定。

</div>

[返回第一百七十五章习题](175_anisotropic_siegel_models_and_weighted_kernel_scaling.md#习题)

## 第一百七十六章

<div data-mb-solution="ch176-ex01-answer" data-mb-for="ch176-ex01">

**176.1** 若 $a>\mu_D(v),b>\mu_D(w)$，由平衡性及定义可知 $v/a,w/b\in D$。凸性给
$$
 \frac{v+w}{a+b}=\frac a{a+b}\frac va+\frac b{a+b}\frac wb\in D,
$$
故 $\mu_D(v+w)\le a+b$，令 $a,b$ 从上方趋近其下确界即得三角不等式。对正实 $r$，由 (176.1) 直接换元知 $\mu_D(rv)=r\mu_D(v)$。对 $|\lambda|=1$，由于 $\lambda D=D$（正反两个模一乘法都保持域），故 $\mu_D(\lambda v)=\mu_D(v)$。将任意非零复标量分解为模与相位即可得 $\mu_D(\lambda v)=|\lambda|\mu_D(v)$；零标量情形亦显然。

</div>

<div data-mb-solution="ch176-ex02-answer" data-mb-for="ch176-ex02">

**176.2** 对非零 $v$，在其复线性张成空间上取 $L_0(\lambda v)=\lambda\mu_D(v)$，其相对范数 $\mu_D$ 的算子范数为一。复 Hahn–Banach 定理将其延拓为 $\mathbb C^n$ 上 $L$，满足 $|L(y)|\le\mu_D(y)$，故 $L$ 将 $D$ 送入圆盘且 $L(0)=0$。于是 $\gamma_D(0;v)\ge |L(v)|=\mu_D(v)$。另一方面 $h(\lambda)=\lambda v/\mu_D(v)$ 为圆盘到 $D$ 的全纯映射，在零点导数为 $v/\mu_D(v)$，由 Kobayashi–Royden 定义 $\kappa_D(0;v)\le\mu_D(v)$。综合 $\gamma_D\le\kappa_D$ 得二者相同；零向量时二者均零。

</div>

<div data-mb-solution="ch176-ex03-answer" data-mb-for="ch176-ex03">

**176.3** 非零向量的 Minkowski 范数 $M$ 是 $16/M^4+1/M^2=1$ 的唯一正根。令 $x=M^2>0$，方程为 $x^2-x-16=0$，唯一正解 $x=(1+\sqrt{65})/2$，故
$$
 \mu_E(2,1)=\sqrt{\frac{1+\sqrt{65}}2}.
$$
而欧氏范数为 $\sqrt5$，两者不同（因为 $(1+\sqrt{65})/2<5$）。即使两坐标方向上的轴单位长度分别是普通模长，组合向量的长度仍会因单位域的形状而改变。

</div>

<div data-mb-solution="ch176-ex04-answer" data-mb-for="ch176-ex04">

**176.4** 对第一坐标轴单位向量，(176.7) 将它变为目标第一个坐标轴上模 $t^{-1/4}$ 的向量，Minkowski 范数等于该模长；第二坐标轴同理得 $t^{-1/6}$；纯法向单位向量映为最后一个坐标模长 $1/(2t)$，即其范数。故三个所求值分别为 $t^{-1/4},t^{-1/6},1/(2t)$。

</div>

<div data-mb-solution="ch176-ex05-answer" data-mb-for="ch176-ex05">

**176.5** 在 $P_1$ 使用广义 Cayley 映射将它送至目标中心。$P_{e^4}$ 映到 $\zeta=0,\eta=(e^4-1)/(e^4+1)$，该向量的 Minkowski 范数就是 $\eta$ 的模。故由 (176.3) 及双全纯不变性，
$$
 k_S(P_1,P_{e^4})=\operatorname{arctanh}\frac{e^4-1}{e^4+1}
 =\frac12\log\frac{1+\eta}{1-\eta}=\frac12\log(e^4)=2.
$$
由 (176.8) 也为 $|\log(e^4/1)|/2=2$，与各 $m_j$ 的取值无关。

</div>

[返回第一百七十六章习题](176_balanced_convex_domains_and_minkowski_intrinsic_metrics.md#习题)

## 第一百七十七章

<div data-mb-solution="ch177-ex01-answer" data-mb-for="ch177-ex01">

**177.1** 完全 Reinhardt 域和各坐标径向权重使不同多重指标的角向积分正交；Taylor 级数结合角向 Parseval 和径向积分给单项式的完备性。故把这些单项式按其加权范数归一得到正交基，核对角为全部归一单项式平方模的和。次数零为 $\|1\|^{-2}$；总次数一的项只有 $\zeta_j$ 各自贡献 $|\zeta_j|^2/\|\zeta_j\|^2$，及 $\eta$ 贡献 $|\eta|^2/\|\eta\|^2$，余下均为总次数至少四的实单项式。于是得到 (177.2)，没有线性或混合二次项。取对数，常数项为 $\log\|1\|^{-2}$，二次项是原二次项除以 $\|1\|^{-2}$，故按 (177.1) 求混合导数得到 (177.3)。

</div>

<div data-mb-solution="ch177-ex02-answer" data-mb-for="ch177-ex02">

**177.2** 由 $u_j=|\zeta_j|^{2m_j},r=|\eta|^2$，常数范数积分的 Dirichlet 参数是 $(1/m_1,\dots,1/m_d,1,\alpha+1)$，总和 $p$。乘以 $|\zeta_j|^2=u_j^{1/m_j}$ 使该坐标参数从 $1/m_j$ 增到 $2/m_j$，总和从 $p$ 变成 $p+1/m_j$，其他乘积因子保持不变。因此 Gamma 比值给
$$
 \|\zeta_j\|^2/\|1\|^2
  =\Gamma(2/m_j)\Gamma(p)/(\Gamma(1/m_j)\Gamma(p+1/m_j)).
$$
乘 $|\eta|^2=r$ 则将参数 $1$ 改为 $2$，总和改为 $p+1$，得到 $\|\eta\|^2/\|1\|^2=\Gamma(2)\Gamma(p)/(\Gamma(1)\Gamma(p+1))=1/p$。由 (177.3) 取倒数便得切向 $\lambda_j$ 和法向系数 $p$。

</div>

<div data-mb-solution="ch177-ex03-answer" data-mb-for="ch177-ex03">

**177.3** 记 $r=|\zeta|<1$，允许的 $\eta$ 圆盘半径为 $\sqrt{1-r^4}$。无权体积为
$$
 \|1\|^2=2\pi^2\int_0^1r(1-r^4)dr=2\pi^2/3.
$$
乘 $|\zeta|^2=r^2$ 给
$$
 \|\zeta\|^2=2\pi^2\int_0^1 r^3(1-r^4)dr=\pi^2/4 .
$$
对半径 $\sqrt{1-r^4}$ 内的 $\eta$ 圆盘，$\int |\eta|^2dA(\eta)=\pi(1-r^4)^2/2$，故
$$
 \|\eta\|^2=\pi^2\int_0^1 r(1-r^4)^2 dr
           =\pi^2(1/2-1/3+1/10)=4\pi^2/15.
$$
两比值的倒数分别为 $\|1\|^2/\|\zeta\|^2=8/3$、$\|1\|^2/\|\eta\|^2=5/2$，吻合 $(177.6)$ 的 $\lambda_1=8/3$ 与 $p=5/2$。

</div>

<div data-mb-solution="ch177-ex04-answer" data-mb-for="ch177-ex04">

**177.4** 此时 $\sigma=d$，$p=2+\alpha+d$，且每个 $\lambda_j=p$。由 (177.10)，
$$
 g^S_{\alpha,P_t}(v,u)=p\sum_j |v_j|^2/t+p|u|^2/(4t^2).
$$
而 $E_{\mathbf m}$ 就是单位球，Minkowski 范数是欧氏范数，(176.7) 给 $\kappa_S(P_t;v,u)^2=\sum_j|v_j|^2/t+|u|^2/(4t^2)$。因此所有方向上加权 Bergman 长度 $\sqrt{g^S_{\alpha,P_t}}$ 为 Kobayashi–Royden 长度的 $\sqrt p$ 倍，平方尺度才相差 $p$ 倍；这包括法向与纯切向。

</div>

<div data-mb-solution="ch177-ex05-answer" data-mb-for="ch177-ex05">

**177.5** (177.7) 取对数，有
$$
 \log K^S_\alpha(x,x)=\log K^E_\alpha(C(x),C(x))+\log|\chi(x)|^2.
$$
因为全纯 $\chi$ 在每点附近非零，所以可取局部全纯对数 $L$，$\log|\chi|^2=L+\bar L$，其所有复混合二阶导数均零。这说明乘子项不贡献 Bergman Hermitian 形式，剩下对 $C$ 复合之项由全纯链式法则给 (177.8)。若乘子只光滑且非零，结论不必成立：例如 $\chi(z)=e^{|z|^2}$，$\log|\chi|^2=2|z|^2$ 的复混合导数为 $2$，不是零。因此带权度量的上述变换确实需要全纯无零乘子条件。

</div>

[返回第一百七十七章习题](177_weighted_bergman_metrics_on_anisotropic_models.md#习题)
