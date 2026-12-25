# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由命题 1.2，
$$
[h,e]=2abE,\qquad [h,f]=-2acF,\qquad [e,f]=bcH.
$$
因为 $H,E,F$ 都非零，命题 1.5 的三个条件分别等价于
$$
(a-1)b=0,\qquad (a-1)c=0,\qquad bc=a.
$$
若 $a=1$，则必须且只须 $bc=1$，所以 $b\ne0$，$c=b^{-1}$。若 $a\ne1$，则前两式给出 $b=c=0$，第三式再给出 $a=0$。因此全部参数是 $(0,0,0)$ 与 $(1,b,b^{-1})$（$b\in\mathbb C\setminus\{0\}$）。

对于后一类，取
$$
D=\begin{pmatrix}b&0\\0&1\end{pmatrix}.
$$
直接相乘可得 $DHD^{-1}=H$、$DED^{-1}=bE$、$DFD^{-1}=b^{-1}F$，所以三个算子由标准表示同时换基得到。对于 $(0,0,0)$，若 $DHD^{-1}=0$，左右分别乘 $D^{-1}$ 和 $D$ 就会得到 $H=0$，与 $H$ 的定义矛盾。因此平凡作用不是标准表示换基所得。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 设 $W$ 是伴随表示的非零子模，取 $0\ne Y=aE+bH+cF\in W$。由例题 1.11 的伴随作用表，
$$
eY=-2bE+cH,\qquad e^2Y=-2cE.
$$
若 $c\ne0$，则 $e^2Y$ 是 $W$ 中 $E$ 的非零倍数；若 $c=0$ 而 $b\ne0$，则 $eY$ 是这样的向量；若 $b=c=0$，则 $Y$ 本身就是。三种情形都得到 $E\in W$。

同一张表给出 $f(E)=-H$、$f(H)=2F$。由 $W$ 对 $f$ 不变，先得到 $H\in W$，再得到 $F\in W$。命题 1.2 说明 $E,H,F$ 张成整个 $\mathfrak g$，故 $W=\mathfrak g$。伴随表示空间非零，按定义 1.7，它不可约。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 三个给定算子都是复线性的。对任意 $(a,b)\in M$，按先右后左的次序计算，
$$
\begin{aligned}
(he-eh)(a,b)&=(b,0)-(-b,0)=(2b,0),\\
(hf-fh)(a,b)&=(0,-a)-(0,a)=(0,-2a),\\
(ef-fe)(a,b)&=(a,0)-(0,b)=(a,-b).
\end{aligned}
$$
这分别是 $2e(a,b)$、$-2f(a,b)$、$h(a,b)$。由命题 1.5，这三个算子给出表示。

设 $W$ 是一个子模。对任意 $(a,b)\in W$，由 $W$ 对 $h$ 不变，
$$
(a,0)=\tfrac12\bigl((a,b)+h(a,b)\bigr)\in W,\qquad
(0,b)=\tfrac12\bigl((a,b)-h(a,b)\bigr)\in W.
$$
令 $S=\{s\in\mathbb C^2:(s,0)\in W\}$，这是一个线性子空间。若 $(s,0)\in W$，施行 $f$ 得 $(0,s)\in W$；若 $(0,s)\in W$，施行 $e$ 又得 $(s,0)\in W$。因此两个分量允许出现的系数向量恰好来自同一个 $S$。刚才的拆分表明 $W\subseteq S\oplus S$；反过来，若 $a,b\in S$，则 $(a,0),(0,b)\in W$，所以 $(a,b)\in W$。故 $W=S\oplus S$，而且 $S$ 由 $W$ 唯一确定。

反过来，任取线性子空间 $S\subseteq\mathbb C^2$，三个给定算子都把 $S\oplus S$ 送回自身。由第 1.3 节对 $\mathfrak g$ 的子模检验，它就是一个子模。因此全部子模是这些 $S\oplus S$，维数为 $2\dim S$，可能取值是 $0,2,4$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 记 $p_k=x^{3-k}y^k$（$0\le k\le3$）。偏导每次降低一次次数，再乘 $x$ 或 $y$ 补回一次，因此三个算子都保持 $P_3$。具体地，
$$
hp_k=(3-2k)p_k,\qquad ep_k=kp_{k-1},\qquad fp_k=(3-k)p_{k+1},
$$
其中约定 $p_{-1}=p_4=0$；这两处对应的是对不含相应变量的单项式求偏导。

对 $1\le k\le3$，$ep_k$ 所在基向量的 $h$-特征值比 $p_k$ 的大 $2$，所以 $(he-eh)p_k=2kp_{k-1}=2ep_k$。在 $k=0$ 时，两边同为零。对 $0\le k\le2$，$fp_k$ 所在基向量的 $h$-特征值比 $p_k$ 的小 $2$，所以 $(hf-fh)p_k=-2(3-k)p_{k+1}=-2fp_k$。在 $k=3$ 时，两边同为零。最后，对所有 $0\le k\le 3$，
$$
(ef-fe)p_k
=\bigl((3-k)(k+1)-k(4-k)\bigr)p_k
=(3-2k)p_k=hp_k.
$$
在 $k=3$ 时第一项为零，在 $k=0$ 时第二项为零，故这条计算也覆盖两个端点。等式在一组基上成立，所以是算子等式。由命题 1.5，所给算子构成表示。

由 $hp_k=(3-2k)p_k$，在这组基上比较特征向量方程的系数，可知权恰为 $3,1,-1,-3$，并且对 $0\le k\le3$，权 $3-2k$ 的权空间为 $\mathbb C p_k$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 由命题 1.10 逐次施行 $f$，对每个整数 $k\ge0$ 都有
$$
hv_k=(\lambda-2k)v_k.
$$
即使某个 $v_k=0$，这个等式也成立。由命题 1.5，有 $ef=fe+h$，因而
$$
ev_1=(fe+h)v_0=\lambda v_0,
$$
这就是 $k=1$ 的公式。若公式对某个 $k\ge1$ 成立，那么
$$
\begin{aligned}
ev_{k+1}
&=(fe+h)v_k\\
&=k(\lambda-k+1)v_k+(\lambda-2k)v_k\\
&=(k+1)(\lambda-k)v_k.
\end{aligned}
$$
归纳得到所求公式。

命题 1.13 适用于非零权向量 $v$，所以 $f^{\dim V}v=0$。由于 $v_0=v\ne0$，确实存在最大的非零指标 $m$。在公式中取 $k=m+1$，得到
$$
0=ev_{m+1}=(m+1)(\lambda-m)v_m.
$$
复数域中 $m+1\ne0$，又有 $v_m\ne0$，所以 $\lambda=m$。

从 $v_0$ 到 $v_m$ 的每个向量都非零，否则从某一步得到零，以后各步也都只能得到零。这些向量的 $h$-特征值是 $\lambda,\lambda-2,\ldots,\lambda-2m$，两两不同。由命题 1.13 证明中所用的线性代数结论，它们线性无关。它们张成的子空间对 $h$ 不变；$f$ 把每个 $v_k$ 送到下一项，把 $v_m$ 送到零；$e$ 把每个 $v_k$（$k\ge1$）送到上一项的倍数，把 $v_0$ 送到零。由第 1.3 节的子模检验，这就是一个 $m+1$ 维子模。特别地，若 $m=0$，则 $\lambda=0$，所得是一条带平凡作用的直线。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 命题 2.3 给出
$$
ev_0=0,\quad ev_1=3v_0,\quad ev_2=4v_1,\quad ev_3=3v_2.
$$
降算子将 $v_0,v_1,v_2$ 分别送到下一项，并将 $v_3$ 送到零。因此按列记录基向量的像，
$$
[e]=\begin{pmatrix}0&3&0&0\\0&0&4&0\\0&0&0&3\\0&0&0&0\end{pmatrix},\qquad
[f]=\begin{pmatrix}0&0&0&0\\1&0&0&0\\0&1&0&0\\0&0&1&0\end{pmatrix}.
$$
先降两次得到 $f^2v_0=v_2$，再升两次得到 $e^2v_2=4\cdot3\,v_0=12v_0$。相反，先升时第一步 $ev_0$ 就为零，所以 $f^2e^2v_0=0$。最高向量只能先往降低权的方向走，交换两次操作的次序改变了结果。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 每施行 $f=y\partial_x$ 一次，便从 $x$ 的指数取出一个因子，并将一个 $x$ 换成 $y$。归纳得到
$$
f^jx^m=\frac{m!}{(m-j)!}x^{m-j}y^j\quad(0\le j\le m),
$$
而 $j>m$ 时导数链已为零。故由单项式基 $p_j=x^{m-j}y^j$ 到降链基，只需各乘非零的因子 $m!/(m-j)!$。

设 $U$ 是非零子模，选其中的 $P=\sum_j a_j p_j\ne0$。令 $r$ 为最大的 $a_r\ne0$ 的下标。由于 $e=x\partial_y$，对 $j<r$ 的项施行 $e^r$ 会得到零，而最后一项的结果是 $r!a_r x^m$，非零。于是 $x^m\in U$；再施行 $f^j$，由刚才的公式可得到所有 $p_j$ 的非零倍数。因此 $U=P_m$，证明不可约。$m=0$ 时也一样，$r=0$，且仅有常数基向量。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 取 $0\ne v\in V_3$。由于 $eV_3\subseteq V_5=0$，它是权为 $3$ 的最高向量。由定理 2.4，$v,fv,f^2v,f^3v$ 张成一个四维子模 $W\simeq V_3$，其中 $h$ 的权为 $3,1,-1,-3$。

商 $V/W$ 是一维表示，作用算子是标量，交换子均为零。于是 $[e,f]=h$ 迫使 $h=0$，再由 $[h,e]=2e$、$[h,f]=-2f$ 得 $e=f=0$，所以商模平凡。取 $W$ 的一组基，补上商模基向量的任一原像；$h$ 的矩阵是分块上三角，两个对角块分别是 $h|_W$ 和商模上的零算子。故特征多项式是
$$
t(t-3)(t-1)(t+1)(t+3).
$$
这些结论只用了子模、商模和一个最高权链，没用完全可约性。甚至可以从五个不同的根得知这个例子里的 $h$ 可对角化；但一般的模直和结论不能只靠这一例子的特征多项式。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 记 $v_0\in V_m$、$w_0\in V_n$ 为各自的最高向量。若 $A$ 与 $e$ 交换，则 $eAv_0=Aev_0=0$，而 $\ker(e|_{V_n})=\mathbb Cw_0$，所以 $Av_0=cw_0$。若它也与 $h$ 交换，则 $m\,cw_0=n\,cw_0$。当 $m\ne n$ 时，$c=0$，进一步 $A f^jv_0=f^jAv_0=0$，整个 $A$ 为零。

当 $m=n$，以定义中的同一个多项式模 $V_m$ 识别两边，并取相同最高向量。$A f^jv_0=c f^jv_0$ 对整条降链成立，而链是基，所以 $A=cI$。任何标量乘恒等反过来当然与三个算子交换。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 命题 2.8 说明 $\Omega$ 在 $V_2$ 上是 $8I$，在 $V_0$ 上是零。所以投到前者的投影为 $\Omega/8$，投到后者的投影为 $I-\Omega/8$。它们在各直和因子上分别取恒等或零，从而确是所述投影。因为 $\Omega$ 与三个作用算子都交换，这两个投影是模同态。

另一方面，$V_2$ 的中间权为 $0$，而 $V_0$ 整个空间也是权 $0$。若 $B$ 是多项式，$B(h)$ 在这两条直线上都乘同一个数 $B(0)$，不能在前一条取恒等而在后一条取零。故仅凭 $h$ 的多项式无法得到所求投影。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 三类最高权的 Casimir 标量为 $4\cdot6=24$、$2\cdot4=8$、$0$。因此分别在这三个值上取 $1$、在其余两个值上取 $0$ 的插值多项式给出
$$
\Pi_4=\frac{\Omega(\Omega-8I)}{384},\qquad
\Pi_2=\frac{\Omega(24I-\Omega)}{128},\qquad
\Pi_0=\frac{(\Omega-24I)(\Omega-8I)}{192}.
$$
代入任一因子的 Casimir 标量即可验证，这些算子分别投到所列部分。三个算子都是 $\Omega$ 的多项式，故与 $h,e,f$ 交换。两个 $V_2$ 因子上 $\Omega$ 都是 $8I$，任何多项式必在两者上乘同一个标量，不能只保留其中一个副本。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 有 $eu_1=2u_0$、$eu_2=2u_1$，另一份基也一样。取
$$
\begin{aligned}
w_4&=u_0\otimes v_0,\\
w_2&=u_0\otimes v_1-u_1\otimes v_0,\\
w_0&=u_0\otimes v_2-u_1\otimes v_1+u_2\otimes v_0.
\end{aligned}
$$
张量积中权相加，三者依次为 $4,2,0$。$ew_4=0$。对 $w_2$，两项都升为 $2u_0\otimes v_0$，带相反符号抵消。对 $w_0$，第一项升为 $2u_0\otimes v_1$，中间带负号的项升为 $-2u_0\otimes v_1-2u_1\otimes v_0$，最后一项升为 $2u_1\otimes v_0$，也抵消。三个向量非零，故分别生成 $V_4,V_2,V_0$。

这些子模都处于同一个 Casimir 算子的不同特征空间中（标量分别为 $24,8,0$），所以它们的和是直和。维数之和 $5+3+1=9$ 等于 $\dim(V_2\otimes V_2)$，因而是整个空间。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 读出非负权的重数 $d_4=1,d_3=0,d_2=2,d_1=1,d_0=3$，所有 $j>4$ 时 $d_j=0$。由推论 3.3，用同奇偶的相邻重数相减：最高权 $4,2,1,0$ 的重数分别为 $1,2-1,1-0,3-2$，均为 $1$，没有别的因子。故该模同构于
$$
V_4\oplus V_2\oplus V_1\oplus V_0.
$$
维数为 $5+3+2+1=11$，而直接把所给多项式的系数相加也得到 $11$。此处重数相减不能用 $d_j-d_{j+1}$，因为每条降链只经过与最高权同奇偶的权。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 每项 $u_i\otimes v_{r-i}$ 都有权 $m+n-2r$。升算子作用后，在权加 $2$ 的基向量 $u_i\otimes v_{r-1-i}$（$0\le i\le r-1$）上的系数，来自原和式中两个相邻的项：
$$
(r-i)(n-r+i+1)c_i+(i+1)(m-i)c_{i+1}.
$$
它们都为零是 $ew=0$ 的充要条件，因此
$$
c_{i+1}=-\frac{(r-i)(n-r+i+1)}{(i+1)(m-i)}c_i
\qquad(0\le i<r).
$$
因为 $i+1\ge1$ 且 $i\le r-1<m$（若 $r=0$ 则没有这一步），分母非零。不同的 $i$ 对应不同的基张量，故 $c_0=1$ 所得的 $w$ 非零。

对 $(m,n,r)=(2,3,2)$，递推给出 $c_1=-2,c_2=3$。所以 $w=u_0\otimes v_2-2u_1\otimes v_1+3u_2\otimes v_0$，最高权为 $2+3-4=1$，生成一个 $V_1$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 对 $X,Y\in\mathfrak g$、$\varphi\in V_m^*$ 和 $v\in V_m$，
$$
(X(Y\varphi))(v)=\varphi(YXv),\qquad
(Y(X\varphi))(v)=\varphi(XYv).
$$
相减就是 $-\varphi([X,Y]v)=([X,Y]\varphi)(v)$。作用线性，所以这确是表示。设 $\varphi_j$ 是降链基 $v_0,\ldots,v_m$ 的对偶基。因为 $e$ 在原基上永远不产生 $v_m$ 项，$e\varphi_m=0$；而 $hv_m=-mv_m$，所以 $h\varphi_m=m\varphi_m$。由定理 2.4，这个最高向量生成一个维数为 $m+1$ 的不可约模，已占满 $V_m^*$，故 $V_m^*\simeq V_m$。

定理 3.5 中的每个非平凡不可约因子都不含同时被 $h,e,f$ 消去的非零向量：若含有，该向量就张成非零的平凡子模。故题求维数等于张量积分解中 $V_0$ 的重数。$m+n-2r=0$ 且 $r\le\min(m,n)$ 恰在 $m=n$、$r=m$ 时可行，所以维数在 $m=n$ 时为 $1$，否则为 $0$。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 直接应用式 (4.2)：
$$
[E_{13},E_{34}]=E_{14},\qquad
[E_{13},E_{31}]=E_{11}-E_{33}=H_1+H_2,\qquad
[E_{23},E_{14}]=0.
$$
第一项的权是 $\alpha_{14}=\alpha_{13}+\alpha_{34}=\alpha_1+\alpha_2+\alpha_3$；第二项是对角矩阵，在零权空间；第三项是零向量，不提供新的根空间。$H_\star=\operatorname{diag}(3,1,-1,-3)=3H_1+4H_2+3H_3$。在这个对角矩阵上，$\alpha_{13}$、$\alpha_{34}$ 分别取 $4,2$，而 $\alpha_{14}$ 取 $6$，确实相加。高度不是顺序因子的权向量个数，而是指定的根函数在 $H_\star$ 上的值。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 根和的零和代表是 $u_i-u_j+u_a-u_b$。要剩一正一负，必须在两个根之间取消一个正负对，因为每个根内部的两个下标不同。取消 $-u_j$ 与 $u_a$ 要求 $j=a$；取消 $u_i$ 与 $-u_b$ 要求 $i=b$。依此分三类：
$$
\begin{array}{c|c|c}
\text{条件}&\text{根和}&[E_{ij},E_{ab}]\\ \hline
j=a,\ i\ne b&\epsilon_i-\epsilon_b&E_{ib}\\
i=b,\ j\ne a&\epsilon_a-\epsilon_j&-E_{aj}\\
j=a,\ i=b&0&E_{ii}-E_{jj}.
\end{array}
$$
最后一栏由式 (4.2) 得出。若一个正负对也不消掉，就仍有总重数为二的正系数与总重数为二的负系数，不可能是一个根或零；此时式 (4.2) 也给出零括号。因零和代表唯一，不能靠给所有坐标加同一个数将这种向量伪装成根。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 由式 (4.4)，矩阵及三个基本权为
$$
A=
\begin{pmatrix}2&-1&0\\-1&2&-1\\0&-1&2\end{pmatrix},\qquad
\omega_1=\tfrac14(3,-1,-1,-1),\quad
\omega_2=\tfrac14(2,2,-2,-2),\quad
\omega_3=\tfrac14(1,1,1,-3).
$$
每个零和代表由原来的指示向量减去其平均值的全常向量得到；在迹零对角矩阵上这不改变函数。于是
$$
\lambda=\tfrac14(7,-1,-1,-5),\qquad
s_{24}\lambda=\tfrac14(7,-5,-1,-1).
$$
第一项最高标签为 $(2,0,1)$，也可逐个相邻作差检验。四种坐标位置重排时，两个 $-1/4$ 无法区分，其余两个值互异，故权的轨道有 $4!/2!=12$ 个成员。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 自然模中的共同权空间是各坐标直线 $\mathbb C u_i$，对应的对角函数 $\epsilon_i$ 不同。若 $g$ 正规化 $\mathfrak h$，则对任意 $H\in\mathfrak h$，
$$
H(gu_i)=g(g^{-1}Hg)u_i=\epsilon_i(g^{-1}Hg)\,gu_i.
$$
所以 $gu_i$ 仍在某条坐标直线上；因 $g$ 可逆，各像所在的坐标线两两不同。因此存在一个置换 $\sigma$ 和非零数 $c_i$，满足 $gu_i=c_i u_{\sigma(i)}$，即 $g$ 是每行每列各有一个非零元的矩阵。反过来，这样的矩阵共轭任一对角矩阵时只重排其对角元，也保持迹为零，因此确为全部正规化矩阵。

对应到权上的作用是 $\lambda\mapsto\lambda\circ\operatorname{Ad}(g)^{-1}$，将 $\epsilon_i$ 送成 $\epsilon_{\sigma(i)}$。因此在根的零和代表中仅重排坐标。系数 $c_i$ 会改变根空间中个别向量的倍数，例如 $E_{ij}$ 的像是 $(c_i/c_j)E_{\sigma(i),\sigma(j)}$；它们不改变排列所决定的根作用。所有排列都能由排列矩阵实现。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 式 (4.1) 已给 $[H,E_{1n}]=\alpha_{1n}(H)E_{1n}$。若 $a<b$，则由式 (4.2)
$$
[E_{ab},E_{1n}]=\delta_{b1}E_{an}-\delta_{na}E_{1b}=0,
$$
因为 $b$ 不会为 $1$、$a$ 不会为 $n$。对 $H_i$ 取值有 $\alpha_{1n}(H_i)=\delta_{i1}+\delta_{i,n-1}$；由基本权的对偶关系，可写成 $\omega_1+\omega_{n-1}$。当 $n=2$ 时两个下标相同，故就是 $2\omega_1$，不是 $\omega_1$。在伴随表示中，子模的条件恰是对所有与 $\mathfrak g$ 的括号不变，也就是理想。$E_{1n}$ 生成的子模非零，故由定理 4.3 它是整个伴随模。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** $u_a\wedge u_b$ 的权为 $\epsilon_a+\epsilon_b$。标签是指标集合指示向量的三个相邻差，得到
$$
\begin{array}{c|rrrrrr}
(a,b)&(1,2)&(1,3)&(1,4)&(2,3)&(2,4)&(3,4)\\ \hline
\text{标签}&(0,1,0)&(1,-1,1)&(1,0,-1)&(-1,0,1)&(-1,1,-1)&(0,-1,0).
\end{array}
$$
最高向量是 $u_1\wedge u_2$，标签 $(0,1,0)$。由式 (5.2)，$E_{32}(u_1\wedge u_2)=u_1\wedge u_3$，此后 $E_{41}$ 只作用于 $u_1$，得到 $u_4\wedge u_3=-u_3\wedge u_4$。负号来自重排楔积，不来自某个根算子的定义。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 令 $z=u_1\wedge u_2$，在 $W\otimes W\otimes\bigwedge^2W$ 中取 $v=u_1\otimes u_1\otimes z$。三个因子分别被正根算子杀死，权分别是 $\omega_1,\omega_1,\omega_2$，所以 $v$ 具有所需最高权。记 $F_1=E_{21}$，它在 $u_1$ 上给 $u_2$，但在 $z$ 上因出现重复向量而给零。故
$$
\begin{aligned}
F_1v&=(u_2\otimes u_1+u_1\otimes u_2)\otimes z,\\
F_1^2v&=2u_2\otimes u_2\otimes z,\qquad F_1^3v=0.
\end{aligned}
$$
$F_2=E_{32}$ 在前两个因子的 $u_1$ 上为零，但 $F_2z=u_1\wedge u_3$，其上再作用 $F_2$ 为零，故
$$
F_2v=u_1\otimes u_1\otimes(u_1\wedge u_3),\qquad F_2^2v=0.
$$
所以分别以 $F_1$、$F_2$ 下降时，首个零项是三次、二次，对应起点标签 $2,1$ 的两条秩一最高权链。这并未把两种下降动作当成彼此交换。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 固定体积形式 $\operatorname{vol}:\bigwedge^n W\to\mathbb C$，使 $\operatorname{vol}(u_1\wedge\cdots\wedge u_n)=1$。配对
$$
\langle a,b\rangle=\operatorname{vol}(a\wedge b),
\quad a\in\bigwedge^rW,\ b\in\bigwedge^{n-r}W
$$
是完美的：第一组基的每个指标集合仅与补集的基元配成非零值，且值为 $\pm1$。式 (5.2) 在最高阶外幂上给 $X$ 作用为乘 $\operatorname{tr}X$，因为只有替换成同一个基向量的项不重复，留下各个对角系数之和。对迹零 $X$，因此
$$
\langle Xa,b\rangle+\langle a,Xb\rangle
=\operatorname{vol}\bigl(X(a\wedge b)\bigr)=0.
$$
这正说明 $b\mapsto(a\mapsto\langle a,b\rangle)$ 相容于给定的对偶作用。完美性给出同构。由命题 5.2，对偶的最高权因而是 $\omega_{n-r}$，例如自然模的对偶最高权为 $\omega_{n-1}$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 先给全矩阵代数的矩阵单位赋算子 $D_{ab}=x_a\partial_{x_b}$，保持总次数。用求导乘法法则，两个复合中的二阶导数项因次序可换而抵消，留下
$$
[D_{ab},D_{cd}]=\delta_{bc}D_{ad}-\delta_{da}D_{cb}.
$$
这与矩阵单位的括号一致，按线性扩张并限制到迹零矩阵就得到表示。单项式 $x^q=x_1^{q_1}\cdots x_n^{q_n}$ 的权为 $\sum_i q_i\epsilon_i$，因为 $x_i\partial_{x_i}$ 作用为乘 $q_i$。同一总次数的两个指数列之差为零和向量；若它们的权相同，第四章的唯一性强迫指数列相同。

任一非零子模因权投影包含一个单项式。若要把这个单项式改到另一指数列，每步从次数过多的 $b$ 坐标移一单位给次数不足的 $a$ 坐标，施加 $D_{ab}$ 即可；其系数是移出前的 $q_b>0$，在 $\mathbb C$ 中非零。有限次后达到任意次数为 $m$ 的单项式，故子模只能是全模。$x_1^m$ 的权是 $m\epsilon_1=m\omega_1$；任一正根算子对它求的是 $x_b$（$b\ge2$）的导数，故为零。最后，维数是非负整数解 $\sum_i q_i=m$ 的个数 $\binom{m+n-1}{n-1}$，可用 $m$ 个单位与 $n-1$ 个分隔符的排列数得到。$m=0$ 时只剩常数直线，权为零且不可约，公式仍给 $1$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 由练习 5.3 识别 $\bigwedge^2W$ 与 $W^*$，其中 $b$ 送到 $\phi_b(w)=\operatorname{vol}(w\wedge b)$。再用
$$
W\otimes W^*\longrightarrow\operatorname{End}(W),\qquad
v\otimes\phi\longmapsto\bigl(w\mapsto\phi(w)v\bigr)
$$
作同构：自然基与对偶基的张量恰好送到所有矩阵单位。由于对偶作用带负号，张量上的 $X$ 对应 $A\mapsto XA-AX$。$\operatorname{End}(W)=\mathbb C I\oplus\mathfrak{sl}_3(\mathbb C)$，因为任一矩阵可减去 $\operatorname{tr}(A)I/3$ 变成迹零。该分解对交换子作用不变。第一项是维数 $1$、最高权为零的平凡模，第二项维数 $8$，由定理 4.3 是不可约伴随模，最高权为 $\omega_1+\omega_2$。

最后 $\phi_{u_1\wedge u_2}(u_3)=1$，因为将 $(u_3,u_1,u_2)$ 循环为标准次序需要两次交换；在 $u_1,u_2$ 上取值为零。所以 $\phi_{u_1\wedge u_2}=u_3^*$，给定张量送到 $E_{13}$，全落在伴随因子里。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 代入对角矩阵，迹配对矩阵及其逆为
$$
\begin{pmatrix}2&-1\\-1&2\end{pmatrix},
\qquad
\frac13\begin{pmatrix}2&1\\1&2\end{pmatrix}.
$$
故对偶基为 $(2H_1+H_2)/3,(H_1+2H_2)/3$。对角部分在最高向量上的值由逆矩阵给出 $\frac23(a^2+ab+b^2)$。三个正根的对易子分别为 $H_1,H_2,H_1+H_2$，其标量的和为 $2(a+b)$。所以
$$
c(\lambda)=\frac23(a^2+ab+b^2)+2(a+b).
$$

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 自然模最高权的零和代表是 $(1,0,\ldots,0)-\frac1n(1,\ldots,1)$，平方和为 $1-1/n$，正根贡献为 $n-1$，故标量 $n-1/n$。也可直接作用于任意自然基向量：所有根项的和是 $\sum_{i<j}(E_{ii}+E_{jj})=(n-1)I$；对角项在第 $i$ 个向量上的值是其权向量 $e_i-\frac1n(1,\ldots,1)$ 的平方和，同样为 $1-1/n$，故再次得到该标量。

伴随模的最高向量是 $E_{1n}$，最高权的零和代表为 $(1,0,\ldots,0,-1)$。平方和为 $2$，正根贡献是 $(n-2)\cdot1+2+(n-2)\cdot1=2(n-1)$。故伴随标量为 $2n$。伴随模由这个最高向量生成，因为它不可约（第四章的单性命题）。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 取
$$
P=\frac{\Omega-c_W I_V}{c_U-c_W}.
$$
它在商模上为零，故像落在 $U$；其在 $U$ 上为恒等，故像就是 $U$，而且 $P^2=P$。Casimir 与所有作用交换，因而 $P$ 是不变投影，$\ker P$ 是补模。不同不可约模未必有不同标量：在 $\mathfrak{sl}_3$，自然模和对偶自然模最高权分别为 $(1,0)$ 和 $(0,1)$，是两个不同的类；练习 6.1 的公式给二者同为 $8/3$。同标量的情况须用定理 6.5 那样的论证，不能用这个除法。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 记 $L_d$ 为第 $d$ 条超对角线以下（即 $j-i<d$）均为零的上三角矩阵，严格上三角即 $L_1$。矩阵乘积满足 $L_d L_e\subseteq L_{d+e}$，因为中间指标的两段距离相加。若源完满，其像等于像中交换子所张空间，从 $\operatorname{im}\rho\subseteq L_1$ 逐步推出包含于 $L_2,L_4,\ldots$，最终为零。

反例取一维交换 Lie 代数 $\mathbb C T$，令 $T e_2=e_1,\ T e_1=0$。$\mathbb C e_1$ 与商线均为平凡模，但 $T$ 的作用非零，所以整体不是两个平凡模的直和。事实上任一补线有向量 $e_2+c e_1$，其像 $e_1$ 不在该补线，故补线不可能不变。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 可在 $\mathfrak{gl}_n$ 中用 $E_{ij},E_{ji}$ 作迹对偶基求和，因为 $\mathfrak{gl}_n=\mathfrak{sl}_n\oplus\mathbb C I$ 是迹正交分解，额外的 $I,I/n$ 在交换子作用中均给零。于是
$$
\Omega A=\sum_{i,j}[E_{ij},[E_{ji},A]]
=\sum_{i,j}\bigl(E_{ij}E_{ji}A+AE_{ji}E_{ij}-E_{ij}AE_{ji}-E_{ji}AE_{ij}\bigr).
$$
头两和各为 $nA$；后两和各为 $\operatorname{tr}(A)I$，例如 $E_{ij}AE_{ji}=A_{jj}E_{ii}$。故 $\Omega A=2n A-2\operatorname{tr}(A)I$，所求投影是 $I_{\operatorname{End}(W)}-\Omega/(2n)$，作用为 $A\mapsto(\operatorname{tr}(A)/n)I$。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** $D p=4x_1y_1$、$D^2p=4$。另一方面，$D(qh_{1,1})=5h_{1,1}$，$D(q^2)=8q$，$D^2(q^2)=24$。故 $c=1/6$，再解一阶得
$$
h_{1,1}=\frac45x_1y_1-\frac4{15}q,\qquad
h_{2,2}=x_1^2y_1^2-\frac45q x_1y_1+\frac1{10}q^2.
$$
检查 $D h_{1,1}=4/5-(4/15)\cdot3=0$；按上面逐阶构造，$D h_{2,2}=D p-(5h_{1,1}+8cq)=0$。因此得到要求的直和分解。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 对 $(1,0,0)$，正部分和为 $1$，$L=2-1=1$，所以重数 $2$。例如在 $P_{2,1}$ 中，该权由 $x_1^2y_1,x_1x_2y_2,x_1x_3y_3$ 张成，收缩去掉唯一的一条 $q x_1$ 方向。对 $(1,1,-1)$，$L=2-2=0$，重数 $1$，可取 $x_1 x_2 y_3$。对 $(3,-1,-1)$，$L=2-3=-1$，重数零。由 (7.4)，整个 $H_{2,1}$ 的维数为 $(2+1)(1+1)(2+1+2)/2=15$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 按 (7.2)，三个因子及其数据为
$$
\begin{array}{c|c|c|c}
\text{因子}&\text{最高向量}&\dim& c(\lambda)\\ \hline
H_{3,2}&x_1^3 y_3^2&42&68/3\\
q H_{2,1}&q x_1^2 y_3&15&32/3\\
q^2 H_{1,0}&q^2 x_1&3&8/3
\end{array}
$$
最高权标签依次是 $(3,2),(2,1),(1,0)$，乘不变元 $q$ 不改标签。三个维数由 (7.4) 得出且和为 $60$，等于 $\binom52\binom42=10\cdot6$。相应的三个标量分别由练习 6.1 的公式代入得到；例如 $(3,2)$ 给 $\tfrac23(9+6+4)+10=68/3$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 题设配对将每个单项式与交换两组指数的唯一单项式配对，非零值为阶乘的积，所以在 $P_{a,b}\times P_{b,a}$ 上非退化。第一槽的乘 $x_i$ 与第二槽的 $\partial_{y_i}$ 互为伴随；指数匹配时，增加一次所产生的阶乘因子正是相应求导的系数。第一槽的 $\partial_{x_j}$ 同理对应第二槽的乘 $y_j$，交换 $x,y$ 后也成立。因此第一槽的 $x_i\partial_{x_j}-y_j\partial_{y_i}$ 对应第二槽的 $y_j\partial_{y_i}-x_i\partial_{x_j}$，正是 $-E_{ij}$，给出作用相容性。

同一伴随计算说明，第一槽的 $D$ 对应第二槽的乘 $q$。所以 $H_{a,b}$ 与 $qP_{b-1,a-1}$ 正交。若某个 $h\in H_{a,b}$ 还与 $H_{b,a}$ 正交，由 $P_{b,a}=H_{b,a}\oplus qP_{b-1,a-1}$，它就与整个 $P_{b,a}$ 正交，因而为零。交换两个槽可得另一侧也无零化向量。限制配对于是给出所需的对偶模同构，边界 $a=0$ 或 $b=0$ 时 $q$ 那项只是零空间。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 零权的代表必须三个坐标都相等，所以若其和为 $a-b$，它只能是 $((a-b)/3,(a-b)/3,(a-b)/3)$。这个三元组为整数当且仅当 $a\equiv b\pmod 3$。整除时，若 $a\ge b$，正部分和为 $a-b$，故 $L=b$；若 $a<b$，正部分和为零，故 $L=a$。因此零权重数是 $\min(a,b)+1$，不整除时为零。三个例子的重数依次为 $3,0,1$。在 $H_{6,0}=P_{6,0}$ 中，最后的一维就由 $x_1^2x_2^2x_3^2$ 给出。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 一阶梯度是 $2Ax$，取散度得 $\Delta(x^{\mathsf T}Ax)=2\operatorname{tr}A$；又 $\Delta Q=2m$。所以
$$
x^{\mathsf T}Ax=x^{\mathsf T}\left(A-\frac{\operatorname{tr}A}{m}I\right)x+\frac{\operatorname{tr}A}{m}Q.
$$
第一项矩阵无迹，故谐；其余为半径项。任意二次齐次多项式唯一对应复对称矩阵，而迹条件去掉一个自由度，故维数为 $m(m+1)/2-1$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 由 (8.2)，在 $m=3$ 有 $\Delta(Qh_2)=14h_2$、$\Delta(Q^2h_0)=20Qh_0$，后者再取一次 Laplacian 得 $120h_0$。而 $\Delta^2x_1^4=24$，故 $h_0=1/5$。从 $\Delta x_1^4=12x_1^2=14h_2+4Q$ 得 $h_2=\frac67(x_1^2-Q/3)$，它确实谐。最后
$$
h_4=x_1^4-\frac67Qx_1^2+\frac{3}{35}Q^2.
$$
它是原式减去已经给出的两项，作用 $\Delta$ 时恰好抵消，故也是谐；(8.1) 保证这些因子唯一。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 当 $m=3$，(8.1) 给 $\binom{d+2}{2}-\binom d2$，展开是 $2d+1$；当 $m=4$ 给 $\binom{d+3}{3}-\binom{d+1}{3}$，展开是 $(d+1)^2$。在 $d=0$ 两者都是一维常数；$d=1$ 的所有线性多项式都谐，维数分别是 $3,4$。这也与二项式系数的小次数约定吻合。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 在 $m=3,d=4$，(8.3) 先给 $c_1=-12/4=-3$，再给 $c_2=-(2/16)c_1=3/8$。所以 $Z_4=t^4-3t^2Q_y+\frac38Q_y^2$。横向有两个变量，$\Delta_y Q_y=4$、$\Delta_y Q_y^2=16Q_y$，故
$$
\Delta Z_4=12t^2-3(2Q_y+4t^2)+\frac38(16Q_y)=0.
$$
最后 $Z_4(0,1)=1$，核对了规范化。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 设 $L=x_1+i x_2$。当 $d\ge2$，$\Delta(L^d)=d(d-1)L^{d-2}(1+i^2)=0$；$d=1$ 时两次导数都为零。该多项式非零，其旋转轨道的线性张成空间在所有旋转下不变，故由定理 8.3 不可能是真非零子空间。旋转把原先的两个坐标线性形式换成任意旋转得到的正交两方向，例如可换成 $x_1$ 和 $x_3$；保留的是谐性，不是固定的变量集合。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 横向维数为三。$\ell=0$ 时 (9.2) 的首个分式给系数 $-2/(2\cdot3)=-1/3$，得到一维 $\mathbb C(t^2-Q_y/3)$。$\ell=1$ 时 $a=1$，不补半径项，得到三维 $t P_1^{(3)}$。$\ell=2$ 时 $a=0$，直接取五维 $H_2^{(3)}$。三块的维数和 $1+3+5=9$，正好等于 $H_2^{(4)}$ 的维数；轴向最高次不同保证直和。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 此时 $a=3$，$c_1=-6/[2(2+4)]=-1/2$，故提升为
$$
y_1\left(t^3-\tfrac12tQ_y\right).
$$
$\Delta_y(Q_y y_1)=12y_1$，而 $\partial_t^2 t^3=6t$，其余导数项为零；两者抵消，得到谐性。球面上代入 $y_1=\sqrt{1-t^2}\,\omega_1$ 和 $Q_y=1-t^2$，得到 $\frac12\sqrt{1-t^2}(3t^3-t)\omega_1$。轴向符号不是任意选的，比例取决于二阶导数的抵消。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 先按 (9.3) 取得横向次数 $\ell=0,\ldots,d$ 各一次。对每个 $H_\ell^{(m-1)}$ 再做同样限制，$H_r^{(m-2)}$ 当且仅当 $0\le r\le\ell$ 时出现一次。因此固定 $0\le r\le d$ 的重数是 $\#\{\ell:r\le\ell\le d\}=d-r+1$，其他次数为零。$m=5,d=3$ 时，三维各段维数 $1,3,5,7$ 乘重数 $4,3,2,1$，得到 $4+9+10+7=30$，与 $H_3^{(5)}$ 的 $35-5=30$ 一致。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 由链式法则 $\Delta_y=4\partial_u\partial_v$。对 $\ell>0$ 的齐次多项式，混合单项式 $u^a v^{\ell-a}$（$0<a<\ell$）的二阶导数系数非零且所得单项式互异，故不可能彼此抵消。于是 $H_\ell^{(2)}=\mathbb C u^\ell\oplus\mathbb C v^\ell$，而 $\ell=0$ 只有常数。按逆旋转代入的作用，角度 $\theta$ 的旋转分别在这两条线上乘 $e^{-i\ell\theta}$ 与 $e^{i\ell\theta}$。由 (9.1)–(9.3) 的多项式证明（未使用不可约步骤，分母在 $m=3$ 仍非零），固定轴后权是 $-d,-d+1,\ldots,d$，各一次。两条非零权线在复数域已各是一维表示，故整个二维谐块分裂。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 横向记为 $h_\ell,h_r$，$\ell\ne r$。在横向实单位球体上，对向量场 $h_\ell\nabla\overline{h_r}-\overline{h_r}\nabla h_\ell$ 用散度定理。因二者都谐，散度为零。边界外法向是径向，齐次性给 $\partial_\nu h_\ell=\ell h_\ell$ 和 $\partial_\nu\overline{h_r}=r\overline{h_r}$，故
$$
(r-\ell)\int_{S^{m-2}}h_\ell(\omega)\overline{h_r(\omega)}\,d\sigma(\omega)=0.
$$
因为 $r-\ell\ne0$，角向内积为零。固定 $t$ 时 (9.4) 的两个其他因子与 $\omega$ 无关，乘上它们也不改变这个零值。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 依次代入 $j=1,\ldots,6$，$e v_j$ 相对于 $v_{j-1}$ 的系数是 $3,4,3,0,-5,-12$，而 $h$ 的权是 $1,-1,-3,-5,-7,-9$。故子模起点为 $v_4$，权 $-5$。嵌入把 $M(-5)$ 的第 $j$ 个基向量送到 $v_{4+j}$；这些像线性无关，并由普适性知它与三个算子相容。商的基是 $\bar v_0,\bar v_1,\bar v_2,\bar v_3$，其中 $f\bar v_3=0$。$ev_4=0$ 只标明升算子无法跨出尾链，并没有规定 $v_4$ 或 $v_5$ 消失：例如 $ev_5=-5v_4$ 仍留在子模中。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 由普适性，维数就是 $M(\lambda)$ 中被 $e$ 杀死的权 $\mu$ 空间的维数。每个权空间至多一维。$\mu=\lambda$ 时由目标最高向量给出一维；若 $\mu\ne\lambda$，仅当 $\lambda=m\in\mathbb Z_{\ge0}$ 且 $\mu=-m-2$ 时由 $v_{m+1}$ 给出一维；其他情形为零。因此以 $(\mu,\lambda)$ 表示格子，非零格为 $(0,0),(-2,-2),(-1,-1),(-2,0)$。前三个由恒等同态生成，最后一个由把 $M(-2)$ 的第 $j$ 个向量送到 $M(0)$ 的 $v_{j+1}$ 生成。特别是同一 Casimir 不保证两个方向都有非零映射。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** 在 $V_a$ 的降链上，$j(a-j+1)$ 对 $1\le j\le a$ 都非零，所以只有最高权 $a$ 的基线被 $e$ 杀死。这也覆盖 $a=0$ 时的一维情形。命题 10.1 给出 $\operatorname{Hom}(M(\lambda),V_a)$ 在 $\lambda=a$ 时是一维，否则为零；非零图是定理 10.2 的商映射的标量倍。对于 $V_b\to M(\lambda)$，最高生成向量的像必须被 $f^{b+1}$ 杀死，但 $f$ 是向右移的单射，故该像及整个映射都为零。即使 $a=b=\lambda$，商映射方向非零，也没有反向嵌入。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** 从 $D_0=1$ 连乘 $D_{j+1}/D_j=(j+1)(\lambda-j)$ 直到出现零值，更一般地在所有阶段用递推 $D_{j+1}=(j+1)(\lambda-j)D_j$。$\lambda=2$ 时前五个值为 $1,2,4,0,0$，所有 $j\ge3$ 的对角值均为零，根基是 $\operatorname{span}\{v_j:j\ge3\}$。$\lambda=\tfrac12$ 时得到
$$
1,\quad \tfrac12,\quad -\tfrac12,\quad \tfrac94,\quad -\tfrac{45}{2}.
$$
由于再乘的系数都不为零，整个形式没有根基。即使把系数空间限制到有实系数的多项式，$v_2$ 的平方值仍为负，因此非退化不意味着正定。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** 降链每后移一格权减 $2$，故
$$
\operatorname{ch} M(m)=\frac{t^m}{1-t^{-2}},\quad
\operatorname{ch} M(-m-2)=\frac{t^{-m-2}}{1-t^{-2}},\quad
\operatorname{ch}V_m=\sum_{j=0}^{m} t^{m-2j}.
$$
分式按 $t^{-1}$ 的形式级数理解。前两式相减，第二式正好删去第一式中从 $t^{-m-2}$ 起的尾链，所以差为第三式；直和与 $M(m)$ 特征标相等。然而 $f$ 在 $M(m)$ 上是单射，在直和的 $V_m$ 末端有非零核，模同构会保持这一性质，故两者不同构。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 三层最高权为 $\tfrac32,-\tfrac12,-\tfrac52$，相应标量为 $\tfrac{21}4,-\tfrac34,\tfrac54$，彼此不同，所以三层分裂。中间分支是 $M(-\tfrac12)$，投影为
$$
\frac{(\Omega_T-\tfrac{21}4 I)(\Omega_T-\tfrac54 I)}{12},
$$
因为代入 $-\tfrac34$ 时分子标量为 $(-6)(-2)=12$。按总降阶，基的数目为 $\min(2,d)+1$，所问四处依次是 $1,2,3,3$；它们对应的权依次为 $\tfrac32,-\tfrac12,-\tfrac52,-\tfrac92$。也可按分支核对：前三个降阶每次多一条刚从自身最高权开始的链，之后三条不断。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** $E z_1=z_0$ 且 $E F z_0=(\lambda+1)z_0$；因此
$$
w=z_1-\frac{1}{\lambda+1}F z_0
$$
有权 $\lambda-1$，被 $E$ 杀死，且在商里像是 $\bar z_1$。对于 $d=0$，权空间只有 $z_0$；对每个 $d\ge1$，定理 11.1 已知 $F^dz_0,F^{d-1}z_1$ 是基。换成 $F^dz_0,F^{d-1}w$ 只把第二个向量减去第一个的倍数，仍是基。因此两条降链都无截断，合起来在每一权处直和且张满。两链各是子模，并按 (10.1) 同构于 $M(\lambda+1)$ 与 $M(\lambda-1)$。这一步没有借助中央算子。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 碰撞条件为 $i+j=\lambda+3$。当 $\lambda=-2,-1,0$ 时，成对指标分别为 $(0,1),(0,2),(1,2)$，其余参数不碰撞。取 $\lambda=-1$，三层最高权 $1,-1,-3$ 对应标量 $3,-1,3$。整个张量积被 $(\Omega_T-3I)^2(\Omega_T+I)$ 消去，因此
$$
P=\frac{(\Omega_T-3I)^2}{16}
$$
是投影：标量多项式 $P(X)$ 在 $X=-1$ 为 $1$ 且被 $(X-3)^2$ 整除，故 $P(X)^2-P(X)$ 被这两个互素因子的积整除。$(\Omega_T+I)P=0$，投影也在 Casimir 为 $-1$ 的向量上为恒等；所以像正是 $-1$ 特征子模。它在 $W_0$ 上为零，在 $W_1/W_0$ 上为恒等。像中的任意非零向量所在最小滤过层必须有标量 $-1$，因此恰为第一层 $W_1$，不会落到第三层或 $W_0$。这样商映射把投影像同构到 $W_1/W_0\simeq M(-1)$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 设 $A$ 是模自同态。它保持 $H$ 权，$A z_0=a z_0$，$A z_1=d z_1+u Fz_0$，因为权 $0$ 与权 $-2$ 的基分别为 $z_0$ 与 $\{z_1,Fz_0\}$。由 $E z_1=z_0$、$E Fz_0=0$ 和 $A E=E A$ 得 $d=a$。$z_0,z_1$ 的所有降步构成基，所以 $A$ 由这两个像唯一决定。$\Omega_T z_0=0$、$\Omega_T z_1=4Fz_0$，故 $A=aI+(u/4)\Omega_T$；两算子线性无关，且都确实是模自同态。

如果 $T$ 是非平凡直和，投影到其中一项给出非零且非恒等的幂等模自同态。由于 $\Omega_T^2=0$，$aI+b\Omega_T$ 为幂等当且仅当 $a^2=a$、$2ab=b$。这要求 $a\in\{0,1\}$、$b=0$，只有零与恒等两个投影，矛盾。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 当 $\lambda=-2,m=2$ 时，$\tau_0=0,\tau_1=-2,\tau_2=-4$，Casimir 标量为 $0,0,8$。若 $W_1$ 的前两层分裂，$M(-2)$ 的生成元可在权 $-2$ 处抬为 $z_1+aFz_0$。但 $E z_1=2z_0$，$E Fz_0=H z_0=0$，所以不存在被 $E$ 杀死的这样的抬升。

整个 $T$ 被 $\Omega_T^2(\Omega_T-8I)$ 消去；$P=\Omega_T^2/64$ 是投影，因为 $X^2/64$ 在 $X=8$ 为 $1$ 并被 $X^2$ 整除。前两层被 $\Omega_T^2$ 消去，所以 $W_1\subseteq\ker P$；在 $T/W_1$ 上 $P$ 恒等，所以 $\ker P\subseteq W_1$，故相等。投影像与 $T/W_1\simeq M(-4)$ 同构，得到 $T\simeq W_1\oplus M(-4)$。因此同一个张量积可以有一个分离出来的 Verma 分支，同时前两层仍是不可分裂的扩张。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解 12.1。** 先有 $yx^2=(xy+z)x=x^2y+2xz$。再右乘 $x$ 并整理，得到
$$
yx^3=x^3y+3x^2z.
$$
另外
$$
y^2x^2=y(x^2y+2xz)
=(x^2y+2xz)y+2(xy+z)z
=x^2y^2+4xzy+2z^2.
$$
最后一步用了 $zy=yz$，所得各项已是指定的 PBW 顺序。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解 12.2。** 令基元为 $x^a z^b y^c v_\lambda$。由 $a+b=2$、$b+c=3$，$b=0,1,2$ 覆盖全部可能，得到
$$
x^2y^3v_\lambda,\qquad xzy^2v_\lambda,\qquad z^2yv_\lambda .
$$
在混合层，$yxv_\lambda-xyv_\lambda=zv_\lambda$，右边是一个非零 PBW 基元。故前两项不是同一个向量，而且它们相对于 $xyv_\lambda,zv_\lambda$ 作了一次可逆换基。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解 12.3。** 第一根的标签为二，秩一公式在 $k=3$ 时给 $e_1x^3v_\lambda=0$；$e_2$ 与 $x$ 交换也杀死它。由 PBW 它非零。其权 $\mu=\lambda-3\alpha_1$，用 $\alpha_1(h_1)=2$、$\alpha_1(h_2)=-1$ 得
$$
(\mu(h_1),\mu(h_2))=(2,-5/2)-3(2,-1)=(-4,1/2).
$$
由命题 12.2，$M(\mu)\hookrightarrow M(\lambda)$，像由 $x^3v_\lambda$ 生成。第二根标签为 $-5/2$，不等于任何非负整数，所以对应的秩一链没有奇异向量。这里没有据此排除其他混合层的奇异向量。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解 12.4。** 标签和为 $-1$，所以 (12.1) 给 $(-2xy+yx)v_\lambda$，权为 $\lambda-\alpha_1-\alpha_2$。第二根标签为一，给单根奇异向量 $y^2v_\lambda$，权为 $\lambda-2\alpha_2$。它所生成的 Verma 子模只含从该权再减去简单根非负整数线性组合所得的权。因此在相对 $\lambda$ 的下降双次数中，第二项至少是二；混合奇异向量的第二项只有一，必不属于此子模。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解 12.5。** (12.1) 退化成 $-yxv_\lambda$，所以混合奇异向量可取 $yxv_\lambda$。因为第一根标签为零，$xv_\lambda$ 本身已是奇异向量，其权 $\mu=\lambda-\alpha_1$ 的第二标签是 $\mu(h_2)=-1-(-1)=0$。在它所生成的 $M(\mu)$ 中，第二根秩一链第一次下降 $y(xv_\lambda)$ 就成为奇异向量。它不为零，并且正是混合层的向量。它生成的是这个 Verma 子模内部的子模，不是并列的新分量。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解 13.1。** 两简单根标签分别为 $(2,-1)$、$(-1,2)$。于是 $E_0$ 的标签为 $(0,0)$，$E_1$ 依次为 $(-2,1),(1,-2)$，$E_2$ 依次为 $(-3,0),(0,-3)$，$E_3$ 为 $(-2,-2)$。对 $E_2$ 的第一项，第二标签零，故在第二根链第一次降权的 $yv_{-2\alpha_1-\alpha_2}$ 是奇异向量；对第二项则因第一标签零，$xv_{-\alpha_1-2\alpha_2}$ 是奇异向量。它们都有 $E_3$ 所需的权，给出 $d_3$ 的两个分量。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解 13.2。** 由 $z=yx-xy$，
$$
x^2z^2=(x^2zy)x-(x^2zx)y.
$$
所以可取 $A=x^2zy$、$B=-x^2zx$，它们的双次数分别是 $(3,2)$ 与 $(4,1)$。右乘 $x,y$ 后均变为 $(4,2)$，与左边一致。作为 $U_-v_0$ 中的向量，它在 $\varepsilon$ 下为零：平凡模上 $x,y,z$ 都作用为零；也可直接用已写出的像 $d_1(A,B)$ 验证。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解 13.3。** 题设等价于 $Ax^2=B(yx+z)$。把 $B$ 写作 $Cx$，其中 $C=yz$，并用 $x(yx+z)=yx^2$，得到 $Ax^2=Cyx^2$。$U_-$ 无零因子，故 $A=Cy=y^2z$。代入第一分量：
$$
A(yx-2xy)+By^2
=C\bigl(y^2x-2yxy+xy^2\bigr)=0 .
$$
所以这一组 $(A,B)$ 确实落在 $\ker d_2$，且正是 $d_3(yz)$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解 13.4。** 在双次数 $(2,2)$，用 $\min(p,q)+1$ 计算，并从各分量减去最高权平移：
$$
\dim E_0=3,\qquad
\dim E_1=2+2=4,\qquad
\dim E_2=1+1=2,\qquad
\dim E_3=1.
$$
平凡模在这个次数为零。由正合性，$d_1$ 在此层满射，秩三；所以 $d_2$ 的像等于四维空间中这一维核，秩一；$d_3$ 注入，秩一。$E_2$ 该层的两个单生成位置分别是乘 $y$ 和乘 $x$，故一条非零核关系是 $(y,x)=d_3(1)$。代入 (13.1)，零结果正由 (13.3) 的两条关系给出。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解 13.5。** 若 $w=Ax=By$，则 $(A,-B)\in\ker d_1$。由 $\ker d_1=\operatorname{im}d_2$，存在 $P,Q\in U_-$ 使其为 $d_2(P,Q)$。取第一分量再右乘 $x$，得到
$$
w=P(yx-2xy)x+Qy^2x=-P x^2y+Qy^2x .
$$
反之 $x^2y$ 显然在 $U_-y$，且按 (13.3) 等于 $-(yx-2xy)x$，也在 $U_-x$。第二个生成元同理，因为 $y^2x$ 显然在 $U_-x$，且等于 $-(xy-2yx)y$。故二者生成所求交。双次数 $(2,2)$ 只允许第一生成元左乘 $y$、第二生成元左乘 $x$，各乘一标量。换序得到
$$
yx^2y=x^2y^2+2xzy=xy^2x .
$$
同一个非零元素张成这一层；非零性也可以由这两个 PBW 项独立直接读出。因此该层恰为一维。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解答。** 在定理 14.1 的递推里依次取 $a=1,2$，得到
$$
f^2e^2=\frac{(\Omega-(h+2)^2-2(h+2))(\Omega-h^2-2h)}{16}.
$$
因为 $f^2e^2$ 的 $h$ 权是零，它与 $h$ 交换。右式作为关于 $h$ 的多项式有非零四次项 $h^4/16$，不能属于 $\mathbb C[\Omega]$：定理中已用 PBW 最高配对次数证明 $h,\Omega$ 代数无关。因此它不在中心；也可用 $h\mapsto h-2$ 的差分非零直接检测到不与 $e$ 交换。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解答。** 三个标量依次为 $5\cdot7=35$、$(-7)(-5)=35$、$1\cdot3=3$。$M(5)$ 有由 $f^6$ 作用于最高向量生成的子模 $M(-7)=L(-7)$，商是六维 $L(5)$，故两个简单因子分别为 $L(-7),L(5)$。$M(-7)$ 本身简单，只有 $L(-7)$ 一个因子。第一项在权 $5$ 处维数为一，第二项的最高权已是 $-7$，故权 $5$ 处是零，不可能同构。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解答。** 取 $p_3(t)=t^2/9$ 及 $p_0(t)=1-t^2/9$。前者模 $t^2$ 为零、模 $t-3$ 为一；后者恰好反过来。它们相加为一，且
$$
p_3(t)^2-p_3(t)=\frac{t^2(t-3)(t+3)}{81}.
$$
所以代入 $\Omega$ 后为零；$p_0^2-p_0$ 是同一差值，$p_0p_3$ 是其负值。因此两个投影幂等、互斥，并从同余看出其像分别是指定的广义特征子空间。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解答。** 前两项指定的中心值是 $8$，根为 $2,-4$；第三项的中心值是 $-1$，只有重根 $-1$。在中心值 $8$ 的块，权 $2$ 只在 $M(2)$ 出现一次，权 $-4$ 在两项中各出现一次，故长度为 $1+2=3$。在中心值 $-1$ 的块，权 $-1$ 恰出现一次，故长度为一。直接看简单因子，$M(2)$ 含 $L(-4)$ 且商为 $L(2)$，$M(-4)$ 已简单；另一块中 $M(-1)=L(-1)$ 也简单。因此逐块分别得到三个与一个因子，同权计数相合。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解答。** 方程 $\nu(\nu+2)=-5/9$ 的根为 $-1/3,-5/3$，两者相差 $4/3$，不在同一 $2\mathbb Z$ 陪集中；二者都不是非负整数。由第十四章的半单性，结合两个最高权空间的维数，
$$
V\simeq M(-1/3)^{\oplus2}\oplus M(-5/3).
$$
权 $-7/3=-1/3-2$ 只在第一类模出现，重数二；$-11/3=-5/3-2$ 只在第二类出现，重数一；$-1$ 不在这两个陪集中，重数零。中心标量只给出可用的两个最高权，不能确定各取多少份；这里的重数依赖另给的两个维数。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解答。** 此时 $\mu=-2$，两条链为 $f^jz_0$ 与 $f^jz_1$（$j\ge0$），其中 $z_0,z_1$ 的权分别为 $-2,0$，且 $ez_0=z_1,\ ez_1=0$。$z_1$ 生成 $M(0)$，余下的一条链在商中给 $M(-2)$；两个中心值均为零，故 $\Omega^2$ 消去整个 $Q$，只有中心块 $0$，投影是恒等。直接算
$$
\Omega z_0=(h^2+2h)z_0+4fez_0=4fz_1\ne0 .
$$
若列分裂，两个 Verma 直和项上中心算子都为零，这和上式矛盾。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解答。** 从最高的子模向商列出四个 Verma 模为 $M(2),M(0),M(-2),M(-4)$，中心值是 $8,0,0,8$。各对应因子能把当前滤过项压入此前一项，且因子可交换，所以 $t^2(t-8)^2$ 代入 $\Omega$ 后为零。取
$$
p(t)=3(t/8)^2-2(t/8)^3 .
$$
它模 $t^2$ 为零。若写 $t/8=1+w$，则 $p(t)=1-3w^2-2w^3$，故模 $(t-8)^2$ 为一。因此 $p^2-p$ 被两个互素因子的积整除，代入得到的就是 $Q^{[8]}=P(-4)$ 的投影。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解答。** 由代表性质 $\operatorname{End}_U(P(\mu))\cong P(\mu)_\mu$ 作为向量空间。式 (15.1) 的子模 $M(m)$ 在权 $\mu$ 恰有降到 $f^{m+1}v$ 的一维，商 $L(\mu)$ 在其最高权也为一维，所以总维数为二。中心算子 $N=\Omega-c$ 在其中非零且 $N^2=0$（见 (15.2)），不可能是恒等的非零标量倍。于是 $1,N$ 为基，且乘法就是 $\mathbb C[t]/(t^2)$，其中 $t$ 送到 $N$。另一方面 $\operatorname{End}_U(M(m))\cong M(m)_m$ 一维，因此其代数是由恒等算子生成的标量代数。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解答。** $\operatorname{Hom}_U(M(m),P(\mu))\cong P(\mu)_m$，其中商 $L(\mu)$ 无权 $m$，故空间一维，由非零的 $j$ 生成。反向有 $\operatorname{Hom}_U(P(\mu),M(m))\cong M(m)_\mu$，也是一维，非零复合 $iq$ 给一个基向量。由于 $qj=0$，先 $j$ 后 $iq$ 的复合为零；而 $jiq$ 先满射到 $L(\mu)$ 再经两个单射，所以非零。后者的像正是 $P(\mu)$ 最内层的 $L(\mu)$，其平方为零，因为中间会出现 $qj$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解答。** 设原注入把 $L(-3)$ 的最高向量 $w$ 送到 $f^2v$，其中 $v$ 是 $M(1)$ 的最高向量。推送后在中间模的商构造中，令 $\bar v$ 表示由 $(0,v)$ 得到的权 $1$ 向量，$\bar w$ 是注入的 $w$，则关系是 $f^2\bar v=a\bar w$。$L(-3)$ 没有权 $1$，故 $\bar v$ 是指定商最高向量的唯一权 $1$ 提升。若有分裂，该提升必须满足 $L(1)$ 的关系 $f^2\bar v=0$，于是 $a=0$；反过来 $a=0$ 时，$\bar v,f\bar v$ 构成一个映到 $L(1)$ 同构的子模，给出分裂。一个固定两端的等价必保持 $\bar v,\bar w$，因此必须保持 $a$。

若 $a,b\ne0$，把推送的第一分量 $L(-3)$ 乘 $b/a$，第二分量 $M(1)$ 保持恒等；关系 $(-az,i(z))$ 就被送到 $(-bz,i(z))$。所得商模同构，但通常不在左端保持标记。因此非零 $a$ 的中间模作为无标记模都同构。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 这两个双次数都有一个指标为零，没有入射方程的倍数可商去。所以前者是 $X_i$ 张成的 $V^\vee$，后者是 $Y_i$ 张成的 $V$。由逆代入公式微分得 $E_{12}\cdot X_1=-X_2$、$E_{12}\cdot X_2=E_{12}\cdot X_3=0$，而 $E_{12}\cdot Y_2=Y_1$、$E_{12}\cdot Y_1=E_{12}\cdot Y_3=0$。再由 $E_{23}$、两条简单对角线的作用，$X_3$ 是最高权 $(0,1)$ 的向量，$Y_1$ 是最高权 $(1,0)$ 的向量。最高权不同，因此这两个不可约模虽然同为三维，不能相互替换。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** 分别缩放两个射影代表使 $X_1=Y_3=1$，方程变为 $Y_1+X_2Y_2+X_3=0$。于是 $X_2,X_3,Y_2$ 自由，而 $Y_1=-X_2Y_2-X_3$；图为仿射三维空间。取 $X_2=Y_2=0,X_3=1$，则 $Y_1=-1$，所以 $X_3Y_1$ 在该点取 $-1$。任何入射方程的倍数在旗标上恒零；因此这一截面在商中不为零。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** 双线性多项式 $f_T(v,\phi)=\phi(Tv)$ 唯一对应一个 $T\in\operatorname{End}(V)$。$Q=f_{I_3}$，所以取商就是模标量矩阵。从每个等价类取唯一迹零代表 $T-\frac{\operatorname{tr}T}{3} I_3$，同构到 $\mathfrak{sl}_3$。逆代入给 $(g\cdot f_T)(v,\phi)=\phi(gTg^{-1}v)$，故群作用是共轭；在单位元微分给 $A$ 作用成 $[A,T]$，即伴随作用。变形关系只有 $\sum_i X_iY_i=0$。单独一个 $X_iY_i$ 对应对角矩阵单位而不是标量，迹零代表非零；删去它会额外杀掉一个真实的截面。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** 最高权按 $(b,a)$ 读为 $(1,2)$，维数为 $3\cdot2\cdot5/2=15$。令 $P=X_1^2Y_1$。有 $D P=2X_1$。对 $Q X_1$，由 $D Q=3$ 和乘积法则另得 $X_1$，故 $D(QX_1)=4X_1$。所以
$$
P_{\mathrm{harm}}=X_1^2Y_1-\tfrac12 QX_1
$$
是谐的，并与 $P$ 相差入射方程倍数。第七章中谐空间与这些倍数直和，因此没有另一个谐代表。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 三个指数都负、总和为 $-4$，只能是一个 $-2$ 配两个 $-1$。令 $\gamma_i$ 为第 $i$ 个指数取 $-2$ 的 Laurent 类，令 $\omega=[u_1^{-1}u_2^{-1}u_3^{-1}]$ 张成 $H^2(\mathcal O(-3))$。乘 $u_j$ 时，$j=i$ 给 $\omega$；若 $j\ne i$，有一个原指数 $-1$ 变为零，所以乘积可在只倒置另外两个坐标的交集写出，其二次类为零。故 $u_j\gamma_i=\delta_{ji}\omega$，以 $(u_1,u_2,u_3)$ 与 $(\gamma_1,\gamma_2,\gamma_3)$ 为基时矩阵是 $I_3$。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解答。** 取两个一次基 $\gamma_u=[u^{-2}v^{-1}]$、$\gamma_v=[u^{-1}v^{-2}]$，其与零次基 $u,v$ 相乘只在同名指标上得到 $\omega=[u^{-1}v^{-1}]$；另外两个交叉项各有一个变量指数为零，给边界。故配对矩阵是 $I_2$。若基变换在 $E$ 上为 $\operatorname{diag}(\lambda,\mu)$，坐标 $u,v$ 的因子为 $\lambda^{-1},\mu^{-1}$，故 $\gamma_u,\gamma_v$ 的因子分别为 $\lambda^2\mu,\lambda\mu^2$。这正是 $E\otimes\det E$ 的两条对角因子，与 $m=1$ 的 (17.1) 一致。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解答。** 对 $(-2,1)$ 在第一指数用 (17.3)，到 $(0,0)$ 并将上同调次数减一。故只有原来的 $H^1$ 非零，且是平凡的一维表示。对 $(-3,1)$，同样一步到 $(1,-1)$，后者沿保留 $\ell$ 的投影相对次数为 $-1$，全部直接像为零，因此原来所有上同调为零。第二例说明先前不显眼的消失条件可以在换元后才显现在某个指数上，起始两指数都不等于 $-1$ 并不足够。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解答。** 依次在第一、第二、第一指数应用换元，
$$
(-2,-2)\longmapsto(0,-3)\longmapsto(-2,1)
\longmapsto(0,0).
$$
每一步都满足被换掉的指数至多为 $-2$，并把上同调次数减一。终点只有零次，即平凡表示，故原来只在 $H^3$ 出现一个平凡表示。Euler 特征为 $(-1)(-1)(-2)/2=-1$，与这个奇数次的一维空间相符。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解答。** $A=4,B=-3$ 给三元组 $(1,-3,0)$，只有后两个位置产生倒序。排成 $(1,0,-3)$ 后，差为 $1,3$，减一得 $(a',b')=(0,2)$，故只在一次出现最高权 $(2,0)$ 的模，维数为 $1\cdot3\cdot4/2=6$。直接在原来的第二指数应用 (17.4)，也一步到 $(0,2)$ 并把一次变为零次。终点的第二坐标次数作用在自然模变量 $Y_i$ 上，第一坐标次数作用在对偶模变量 $X_i$ 上，故最高权读成 $(b',a')$ 而不是双次数本身。这里对应 $\operatorname{Sym}^2 V$，不是其对偶。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解答。** 从第一指数开始是
$$
(-3,-4)\longmapsto(1,-6)\longmapsto(-4,4)\longmapsto(2,1).
$$
从第二指数开始是
$$
(-3,-4)\longmapsto(-6,2)\longmapsto(4,-3)\longmapsto(2,1).
$$
每一步被替换的指数都不大于 $-2$；两条路径各使上同调次数减三，所以原来唯一的非零次是 $H^3$。终点的零次表示最高权为 $(1,2)$，维数为 $3\cdot2\cdot5/2=15$。两条等变识别均将原上同调同构到这一不可约模；这只给出相同的表示类型，并不声称路径产生的具体同构映射相等。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 解答。** 三阶左侧明确为
$$
(A_1+A_2+A_3)^{\otimes3}
-\sum_{1\le i<j\le3}(A_i+A_j)^{\otimes3}
+\sum_{i=1}^3 A_i^{\otimes3}.
$$
例如带标签项 $A_1\otimes A_1\otimes A_2$ 在全和中出现一次，在二元和 $(A_1+A_2)^{\otimes3}$ 中再出现一次但取负，因此抵消。带标签项 $A_1\otimes A_2\otimes A_3$ 只在全和中出现，系数一；任一排列同理。这个展开只用张量积对每个槽的线性性，不在一个槽中相乘，所以无需对 $A_i A_j$ 与 $A_j A_i$ 作任何假设。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 解答。** 令 $P(t)=(A+tI_2)^{\otimes2}$。三点在 $t=0$ 处的 Lagrange 基值分别为
$$
\frac{(-2)(-3)}{(1-2)(1-3)}=3,\qquad
\frac{(-1)(-3)}{(2-1)(2-3)}=-3,\qquad
\frac{(-1)(-2)}{(3-1)(3-2)}=1.
$$
故 $A^{\otimes2}=3P(1)-3P(2)+P(3)$。$A+jI_2$ 的对角项是 $j,2+j$，$j=1,2,3$ 时都可逆。对 $e_2\otimes e_2$，右侧系数为 $3\cdot9-3\cdot16+25=4$，正是 $A^{\otimes2}$ 在该向量上的系数。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 解答。** 交替求和给出关系
$$
\sum_{\sigma\in\mathfrak S_3}\operatorname{sgn}(\sigma)P_\sigma=0.
$$
确实，它将纯张量送到三次交替张量，而三向量在二维空间线性相关，这样的交替多线性表达必为零。另一面，$P_{(12)}$ 将 $e_1\otimes e_2\otimes e_1$ 送到不同的基向量 $e_2\otimes e_1\otimes e_1$，因此并非恒等。双中心化定理谈的是群代数在 $\operatorname{End}(W)$ 中的像及其中心化子，并不要求群代数到这个像的映射单射；上述关系恰位于核中。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 解答。** 令 $P=P_{(12)}$，则 $(I+P)/2$、$(I-P)/2$ 分别投影到对称及交替部分，维数为 $d(d+1)/2$、$d(d-1)/2$。因为两个特征值 $1,-1$ 不同，一个算子与 $P$ 交换恰当它保持这两个部分，故中心化子的维数为
$$
\left(\frac{d(d+1)}2\right)^2+\left(\frac{d(d-1)}2\right)^2.
$$
由定理 18.2，这个中心化子就是 $\operatorname{GL}(V)$ 张量作用矩阵的线性包。每部分上的线性包是全矩阵代数，若有非零不变子空间，它必须对所有这样的矩阵不变，只能是整个部分。因此二者分别不可约。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 解答。** 在张量基上，取对角位置 $(i_1,\ldots,i_r)$ 的系数为 $\prod_{j=1}^r g_{i_j,i_{\sigma^{-1}(j)}}$。取迹就是对所有 $i_j$ 求和。不同循环涉及互不交叠的指标，因此可分别求和；一个长度 $\ell$ 的循环给
$$
\sum_{i_1,\ldots,i_\ell}g_{i_1i_\ell}g_{i_2i_1}\cdots g_{i_\ell i_{\ell-1}}
=\operatorname{tr}(g^\ell).
$$
对 $\sigma=(12)$ 是一条二循环和一个固定点，故所求迹为 $(2^2+3^2)(2+3)=65$。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 解答。** 因 $\Lambda^3V=0$，(19.2) 的核是全部 $\Lambda^2V\otimes V=\det(V)\otimes V$。限制到 $\operatorname{SL}_2$ 后行列式线平凡，故 $M$ 的每一份成为自然二维模。标准排列模的维数为二，因此忘掉排列作用后
$$
V^{\otimes3}\simeq\operatorname{Sym}^3V\oplus V\oplus V
$$
作为 $\operatorname{SL}_2$-模。这两份在 $\mathfrak S_3$ 方向上共同组成标准模的乘积，并不在 $\operatorname{SL}_2$ 方向上粘成一个四维不可约模；选排列重数空间的一组基即可逐份读出它们。维数核对为 $4+2+2=8$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 解答。** 不先选体积形式时，$\Lambda^2V\to V^\vee\otimes\det V$ 的自然映射把 $u\wedge v$ 送到 $w\mapsto u\wedge v\wedge w$；在一组基上其三个生成元给出对偶基乘体积元，故是同构。再张量 $V$ 得 $\operatorname{End}(V)\otimes\det V$。对秩一算子 $w\otimes\phi$，迹等于 $\phi(w)$，所以楔积正是此恒等式张上行列式线。限制到 $\operatorname{SL}_3$，体积线平凡，核是 $\mathfrak{sl}_3$；作为 $\operatorname{GL}_3$-模，核是共轭作用下的 $\mathfrak{sl}_3$ 张上 $\det V$，而非未扭曲的伴随作用。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 解答。** $\operatorname{tr}g=6$，$\operatorname{tr}(g^3)=1+8+27=36$，所以 $\chi_m(g)=(216-36)/3=60$。外三次的迹是 $1\cdot2\cdot3=6$，全张量幂的迹是 $216$，故完全对称部分的迹是 $216-6-2\cdot60=90$。直接数三次单项式：三次都是同一变量的项给 $36$，次数型 $(2,1)$ 的各项给 $(1^2+2^2+3^2)(1+2+3)-36=48$，三个变量各一次给 $6$，总和为 $90$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 解答。** 记 $C=P_{(123)}$。对称和交替投影相加时，三个奇置换的系数相消，三个偶置换的系数都变成 $1/3$。故混合等型投影为
$$
I_W-\tfrac13(I_W+C+C^2)=\tfrac13(2I_W-C-C^2).
$$
用 $v=e_1\otimes e_1\otimes e_2$，$Cv=e_2\otimes e_1\otimes e_1$、$C^2v=e_1\otimes e_2\otimes e_1$。投影的值是 $\tfrac13(2v-Cv-C^2v)$，非零，并且把三个位置依次循环时这组系数之和为零。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 解答。** 令 $a=(e_1\wedge e_2)\otimes e_3$、$b=(e_2\wedge e_3)\otimes e_1$、$c=(e_3\wedge e_1)\otimes e_2$。三个向量楔积后都是 $e_1\wedge e_2\wedge e_3$，因为三循环为偶置换。纯交替截面将该体积向量送到 $(a+b+c)/3$，所以 $a$ 的混合分量是
$$
a-\tfrac13(a+b+c)=\tfrac13(2a-b-c).
$$
三个向量属于不同的张量基位置（$c$ 只差一个外积基符号），因此这个线性组合非零。它的楔积为 $(2-1-1)/3$ 乘体积向量，恰为零。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** 按中间那一列的幂次为 1、末列为常数展开，得
$$
\Delta(x)=x_1^2x_2+x_2^2x_3+x_3^2x_1-x_1^2x_3-x_2^2x_1-x_3^2x_2 .
$$
令 $x_j=e^{i\theta_j}$。将 $|\Delta|^2$ 展开时，每对不同单项式必在至少一个坐标上给出非零整数频率，其圆周平均为零；相同单项式的乘积贡献 1。留下六个对角项，范数平方就是 6。把各坐标设为 1 只是在重复特征值处取点值，$\Delta(1,1,1)=0$，不是在正则特征值点集上积分。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** 把 $\lambda$ 换成 $\lambda+(q,\ldots,q)$，分子行列式第 $i$ 行每项都多出 $x_i^q$。逐行提出后除以不变的分母，得到新特征标 $(x_1\cdots x_d)^q s_\lambda(x)$。这是 $\det^q\otimes L_\lambda$ 的特征标；也可从一维扭转保持不可约、且最高权各坐标加 $q$ 直接辨认表示。展开维数积时分子只用到坐标差，故维数不变。对 $(3,3,3)$，扭转来自零分拆，特征标就是 $(x_1x_2x_3)^3$，仅一维。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** 只有 $i=1$ 的因子不一定是 1，故
$$
\dim L_{(m,0,\ldots,0)}
=\prod_{j=2}^d\frac{m+j-1}{j-1}
=\frac{(m+d-1)!}{m!(d-1)!}.
$$
这个整数也数齐次 $m$ 次的对称单项式，把 $m$ 个重复指标的数量分给 $d$ 个基向量等价于取 $d$ 元非负整数解。$e_1^m$ 为最高向量，权 $(m,0,\ldots,0)$；完全可约时，至少一份不可约分量含这条最高权。它由刚才的维数已经占满整个空间，因此是全部。$m=0$ 或 $d=1$ 时也成立，空积按 1 计算。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** 分子是 $x^{a+1}y^b-x^by^{a+1}$，分母是 $x-y$。令 $k=a-b$，先提出 $(xy)^b$，再用差幂的有限和，得
$$
s_{(a,b)}(x,y)
=(xy)^b\frac{x^{k+1}-y^{k+1}}{x-y}
=\sum_{j=0}^{k}x^{a-j}y^{b+j}.
$$
其 $k+1$ 个不同对角权为 $(a-j,b+j)$，各一次，维数 $k+1$。特别当 $a=b$ 时只剩行列式的 $b$ 次幂；当 $a>b$ 时，它也就是 $\det^b$ 扭转第 $a-b$ 对称幂。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** 作用写为 $gB\operatorname{adj}(g)$，所以是多项式表示，并且原来的共轭式表明保持迹零条件。对角矩阵作用在 $E_{ij}$（$i\ne j$）上时，权单项式是 $(x_1\cdots x_d)x_i/x_j$；迹零的对角子空间权单项式是 $(x_1\cdots x_d)$。最大权由 $E_{1d}$ 给出，记为 $\lambda=(2,1,\ldots,1,0)$。严格上三角的每个 $E_{ij}$ 都与 $E_{1d}$ 交换，行列式一维因子的导数在这些矩阵单位上又为零，故这确是最高向量。

式 (20.7) 中，两坐标都在中间的因子全为 1；第一坐标对中间、以及中间对最后的两批乘积，各为 $d-1$，例如前一批是 $\prod_{j=2}^{d-1} j/(j-1)$。首尾这对给出 $(d+1)/(d-1)$。所以 $\dim L_\lambda=d^2-1$，连 $d=2$ 的空积情形也涵盖。一个这样的不可约分量已占满迹零矩阵空间，因而限制不是仅仅含有它，而正是它。目标权 $(1,\ldots,1)$ 恰来自迹零对角子空间，重数 $d-1$。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** 交错迫使 $\mu_1=3$，而 $\mu_2$ 可取 $1,2,3$。顶行总和为 7，故三条
$$
L_{(3,1)}\boxtimes\mathbb C_3,\qquad
L_{(3,2)}\boxtimes\mathbb C_2,\qquad
L_{(3,3)}\boxtimes\mathbb C_1
$$
的维数依次是 $3,2,1$，合计 6。直接计算原模，坐标对 $(1,2),(1,3),(2,3)$ 的维数因子依次为 $1,2,3$，乘积也为 6；次数没有取反，因为最右对角元在字符中是 $z$，不是其倒数。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** 记第二行为 $\mu$，底行为 $(u)$。由顶行有 $2\le\mu_1\le3$、$0\le\mu_2\le2$。权 $(2,2,1)$ 迫使 $u=2$ 且 $|\mu|=4$，故只有 $\mu=(2,2)$ 或 $\mu=(3,1)$；两者均夹住 $u=2$。因此两条图样是 $(3,2,0)\succ(2,2)\succ(2)$ 和 $(3,2,0)\succ(3,1)\succ(2)$，重数 2。权 $(3,0,2)$ 迫使 $u=3$ 且 $|\mu|=3$，从和看可取 $(2,1)$ 或 $(3,0)$，但前者不夹住 3。唯一的图样是 $(3,2,0)\succ(3,0)\succ(3)$，重数 1。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** 若上行相邻两项全相等为 $m$，交错把下行每一项夹为 $m$，所以每行都唯一；长 $k$ 的行总和为 $km$。权因此为 $(m,\ldots,m)$。总维数一，且特征标在对角矩阵上为 $(x_1\cdots x_d)^m$；这是行列式的 $m$ 次幂。也可以直接按每一行提出 $x_i^m$，从行列式商验证。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** 除 $\mu_r$ 可取 $0$ 或 $1$ 外，每个夹逼区间端点相同。选择 1 得下行 $r$ 个 1，末次数为 0；选择 0 得下行 $r-1$ 个 1，末次数为 1。写 $U=\mathbb C^{d-1}$，以 $e_d$ 张成最后坐标。外积基或不含 $e_d$，或恰含一次，所以
$$
\bigwedge\nolimits^r(U\oplus\mathbb Ce_d)
=\bigwedge\nolimits^r U
\ \oplus\ (\bigwedge\nolimits^{r-1}U)\wedge e_d .
$$
第一项末坐标作用平凡；第二项因 $e_d$ 得一次幂。第五章的外幂最高权正好给出这两个标签，满外幂或零次外幂都按各自的一维表示处理。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** 两个候选都令末权为 0，故第三行总和为 6。第三行逐坐标至多 $(4,1,1)$，而上界之和正好是 6，只能取到这一行。再看 $(3,3,0,0)$，第三坐标也为零，要求第二行总和仍是 6；但第二行至多 $(4,1)$，总和至多 5，矛盾。对 $(3,2,1,0)$，第二行和应为 5，因而正好取 $(4,1)$，它与 $(4,1,1)$ 交错。底行取 $(3)$，在 1 与 4 之间，完全可行。整条链被唯一锁定，故第二个候选的重数是一。

</div>

## 第二十二章

[返回章末习题](22_symplectic_contraction_and_lefschetz_strings.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** $\mathsf C e_1=0$，而 $Le_1=\Omega_2\wedge e_1$，删除第二对便是 $e_1$，因此 $[\mathsf C,L]e_1=e_1$。另一方面 $L\Omega_1=\Omega_1\wedge\Omega_2$，删除任一对得到另一对，所以 $\mathsf C L\Omega_1=\Omega_1+\Omega_2$；$\mathsf C\Omega_1=1$ 又给 $L\mathsf C\Omega_1=\Omega_1+\Omega_2$，故第二个交换子是零，分别对应 $2-1$ 和 $2-2$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 不同 $\Omega_i$ 交换，同一对平方为零，故 $\Omega^2=2(\Omega_1\Omega_2+\Omega_1\Omega_3+\Omega_2\Omega_3)$，$\Omega^3=6\Omega_1\Omega_2\Omega_3$，省略楔号。每个 $\Omega_i\Omega_j$ 被缩成 $\Omega_i+\Omega_j$，故 $\mathsf C\Omega^2=4\Omega$；三对乘积被缩成三项二对乘积，故 $\mathsf C\Omega^3=3\Omega^2$。对 $p=0,r=3$，式（22.5）给出的系数分别为 $2(3-0-2+1)=4$ 与 $3(3-0-3+1)=3$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 此时 $\bigwedge^4V=LP^2\oplus L^2P^0$，两项维数分别为 $\binom 62-1=14$ 和 $1$，相加为 $\binom 64=15$。因 $\mathsf C v=\Omega_1+\Omega_2$，取 $w=\Omega_1+\Omega_2-\tfrac23\Omega$，则 $\mathsf Cw=2-\tfrac23\cdot3=0$。由式（22.5），$\mathsf C Lw=w$，而 $\mathsf C\Omega^2=4\Omega$，故令 $c=1/6$ 就有 $\mathsf C(Lw+c\Omega^2)=\Omega_1+\Omega_2$。$\mathsf C$ 在次数 $4>r$ 单射，故 $v=Lw+\tfrac16\Omega^2$，并非只有缩并结果相同。也可直接展开：$Lw$ 的三对系数是 $\tfrac23,-\tfrac13,-\tfrac13$（排列为 $12,13,23$），加上 $\tfrac16\Omega^2$ 恰好得到 $1,0,0$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 从 $1$ 出发，非零串为 $1,\Omega,\Omega^2,\Omega^3$，次数依次为 $0,2,4,6$，末项为 $6\Omega_1\Omega_2\Omega_3$。从 $e_1$ 出发，非零串为 $e_1,(\Omega_2+\Omega_3)\wedge e_1,2\Omega_2\wedge\Omega_3\wedge e_1$，次数为 $1,3,5$，末项后任加一对都重复。因为末项是系数为 $2$ 的一个单位外积（至多差符号），$\|L^2e_1\|^2=4$。也能从式（22.5）的范数递推得到系数 $2$ 和 $2$，乘上初始范数平方 $1$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 展开 $\Omega^r$ 时只要同一对用两次就有重复向量而归零。非零项必须每对恰好用一次，因每项次数为二，重新排序这些对不改符号，所以共有 $r!$ 份同一个 $\Omega_1\wedge\cdots\wedge\Omega_r$。辛变换固定 $\Omega$，也固定其非零最高外幂 $\Omega^r$；而任意线性变换在最高外幂的作用标量就是行列式，故辛变换的行列式为 $1$。

</div>

## 第二十三章

[返回章末习题](23_type_c_fundamental_representations_and_weight_counts.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 外幂作用逐项施加，
$$
 E_{12}(f_1\wedge e_2)
 =-f_2\wedge e_2+f_1\wedge e_1=\Omega_2-\Omega_1.
$$
又有 $S_{12}\Omega_1=e_1\wedge e_2$、$S_{12}\Omega_2=e_2\wedge e_1=-e_1\wedge e_2$，所以 $S_{12}(\Omega_1-\Omega_2)=2e_1\wedge e_2\ne0$。$\mathsf C(\Omega_1-\Omega_2)=1-1=0$ 给原始性，但被一个正根送到非零向量，不是最高。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 四个非零权向量为 $e_1\wedge e_2,e_1\wedge f_2,f_1\wedge e_2,f_1\wedge f_2$；各没有完整坐标对，缩并为零。权零的 $\Omega_1-\Omega_2$ 也缩并为零，且与上述四个向量独立。$\binom42-\binom40=5$，故已取到一基。特征标为 $(x_1+x_1^{-1})(x_2+x_2^{-1})+1$。其中 $x_1x_2$ 只来自 $e_1\wedge e_2$，故最高权重数为一。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 三个单取时，每个坐标都贡献 $\pm1$，共有八个权 $\pm\epsilon_1\pm\epsilon_2\pm\epsilon_3$，每个权有一个基项；没有配对，各在 $\ker\mathsf C$。一个单取时，先选第 $i$ 对中的 $v_i=e_i$ 或 $f_i$，权相应为 $\pm\epsilon_i$。余下两对记作 $j,\ell$，这一个权在三次外幂里由 $v_i\wedge\Omega_j,v_i\wedge\Omega_\ell$ 张成。缩并把两项都送到 $v_i$，故核为一维并由 $v_i\wedge(\Omega_j-\Omega_\ell)$ 张成。尤其 $f_1\wedge(\Omega_2-\Omega_3)$ 是所求向量。六个单取权各贡献一维，合计 $8+6=14$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** $\ker E=\mathbb C v_1$，它是唯一被 $E$ 消去的权线。与此同时这条线本身对 $E,H$ 都稳定，是一个非零真子模，所以整体可约。事实上与它互补的 $H$ 权线只能是 $\mathbb C v_2$，而这条线在 $E$ 下不稳定。定理 23.2 还用到了子模的 Hermitian 正交补仍是子模，来自对称的伴随根矩阵也属于辛李代数。一旦真子模能拆出稳定补，两边应各有一条最高线，唯一性才推出不可约。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 总维数为 $\binom84-\binom82=70-28=42$。权零要求每个坐标要么取成对，要么不取。四次外幂里因此有 $\binom42=6$ 个权零外积；低两次的权零由四个 $\Omega_i$ 张成，等变单射 $L$ 恰好去掉四维，故原始权零维数为二。取
$$
 (\Omega_1-\Omega_2)\wedge(\Omega_3-\Omega_4),
 \qquad
 (\Omega_1-\Omega_3)\wedge(\Omega_2-\Omega_4).
$$
对每个 $\Omega_i\wedge\Omega_j$，$\mathsf C$ 给 $\Omega_i+\Omega_j$，将两式展开可见每个线性项都抵消。第一式的 $13$ 系数是 1，第二式的 $13$ 系数是 0 而 $12$ 系数是 1；两式独立。由于维数为二，它们构成基。

</div>

## 第二十四章

[返回章末习题](24_clifford_operators_and_even_half_spin_weights.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 先左楔乘 $u_1$ 后缩并 $\xi_2$，被删项在第二位，结果为 $-u_1\wedge u_3$。先缩并再楔乘，删除位置是第一位，结果为 $u_1\wedge u_3$，故相消。对 $u_1\wedge u_2\wedge u_3$，缩并 $\xi_2$ 给 $-u_1\wedge u_3$；左楔乘 $u_2$ 后重排，额外得一个负号，故复合恢复原向量。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 设 $T=T_{u_1,u_2}$，则 $T\xi_2=u_1,\ T\xi_1=-u_2$，所以括号为 $T_{u_1,\xi_1}+T_{\xi_2,-u_2}=H_1+H_2$。在外积上令 $A=\varepsilon(u_1)\varepsilon(u_2)$，$B=\iota(\xi_2)\iota(\xi_1)$。$A$ 将 $1$ 送到 $u_1\wedge u_2$，在其余三个基向量上为零；$B$ 将 $u_1\wedge u_2$ 送到 $1$，在其余基向量上为零。故 $[A,B]=AB-BA$ 在 $1$ 上特征值为 $-1$，在 $u_1,u_2$ 上为零，在 $u_1\wedge u_2$ 上为 $1$；与 (24.4) 中两项占用数减一相同。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 下面的符号均代表相应符号的 $\tfrac12$。偶次权为 $(---),(++-),(+-+),(-++)$；奇次权为 $(+--),(-+-),(--+),(+++)$，分别由大小为偶数和奇数的指标集产生。正根约定下，$u_1\wedge u_2$ 的 $(++-)$ 是偶次的最高权，$u_1\wedge u_2\wedge u_3$ 的 $(+++)$ 是奇次的最高权；两个外积均被所有提升算子消去。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 若 $A u_j=\sum_i a_{ij}u_i$，则 $\widetilde A=\sum_{i,j}a_{ij}T_{u_i,\xi_j}$：在 $U$ 上读出 $A$，在对偶上读出负转置。$\sum_{i,j}a_{ij}\varepsilon(u_i)\iota(\xi_j)$ 在每一个被删位置把相应基向量改成其 $A$ 像；把新因子从最左侧搬回该位置，搬动符号与缩并符号相消。这正是逐槽施加 $A$ 的外代数推导作用。式 (24.2) 的标量修正合起来为 $-\tfrac12\sum_i a_{ii}$。若 $A=I_U$，推导作用在第 $j$ 次外幂为 $jI$，故所求特征值为 $j-n/2$。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 一个指标未占用贡献 $x_i^{-1/2}$，占用贡献 $x_i^{1/2}$。不分奇偶把指标选项相乘，得 $\chi_{\rm even}+\chi_{\rm odd}=\prod_i(x_i^{-1/2}+x_i^{1/2})$。若占用选项额外取负号，展开式里基向量的符号是 $(-1)^{|J|}$，故 $\chi_{\rm even}-\chi_{\rm odd}=\prod_i(x_i^{-1/2}-x_i^{1/2})$。令各 $x_i^{1/2}=1$，和变成 $2^n$、差变成零，得两个维数都是 $2^{n-1}$。

</div>

## 第二十五章

[返回章末习题](25_odd_spinors_and_exterior_endomorphism_decomposition.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** $\rho(T_{u_1,z})=\varepsilon(u_1)P$ 将 $1$ 送到 $u_1$、将 $u_1$ 送到零，矩阵为 $\left(\begin{smallmatrix}0&0\\1&0\end{smallmatrix}\right)$。$\rho(T_{z,\xi_1})=P\iota(\xi_1)$ 将 $u_1$ 送到 $1$、将 $1$ 送到零，矩阵为 $\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$。先矩阵乘法再相减，得对角 $(-1,1)$，即 $2\rho(H_1)$。在 $W$ 上，$T_{u_1,z}z=2u_1$、$T_{u_1,z}\xi_1=-z$；代入括号公式得同一李代数关系。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 三份子空间分别是 $\mathbb C I_S$、$\gamma(W)$、$\operatorname{span}\{[\gamma(v),\gamma(w)]:v,w\in W\}$。按定理 25.3，从 $\Lambda^0 W,\Lambda^1 W,\Lambda^2 W$ 到它们的映射都是单射，且三份为直和，维数依次为 $1,5,10$。最后一个空间是 $\rho(\mathfrak{so}(W,b))$，因为自旋作用就是二次反对称化，且 $T_{v,w}$ 张成正交李代数。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 取 $\varepsilon(u_2)\iota(\xi_2)\iota(\xi_1)N_1N_2$，从右向左施加。$N_1N_2$ 使得只有 $u_1\wedge u_2$ 被保留；对它先缩并 $\xi_1$ 得 $u_2$，再缩并 $\xi_2$ 得 $1$，最后左楔乘 $u_2$ 得题设向量，且没有额外符号。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 取 $z\otimes P\gamma(u_1)1-u_1\otimes1=-z\otimes u_1-u_1\otimes1$。由 $\gamma(z)=P$ 和 $P^2=I_S$，它经 $m$ 的两个分量相消。它非零，因为 $z,u_1$ 线性独立而系数向量均非零。由于 $d=5$、$\dim S=4$ 且 $m$ 满，核的维数为 $5\cdot4-4=16$。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 把第二份乘积逆过来与第一份相邻配对，需要 $d(d-1)/2$ 次不同因子的交换。每一对归成 $\gamma(w_i)^2=I_S/2$，故
$$
\Omega^2=(-1)^{d(d-1)/2}\,2^{-d} I_S .
$$
因此 $\Omega$ 可逆。它与所有 $\gamma(w_i)$ 交换且它们生成 $\operatorname{End}(S)$，所以只能是某个非零标量乘恒等；标量性来自交换关系，不是从平方等式额外选一个根。对给定有序基，乘积本身已规定具体的标量。

</div>


## 第二十六章

[返回章末习题](26_even_clifford_blocks_and_middle_exterior_power.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** 对三元指标 $\{1,2,3\}$，取外部指标 $4$，把 $\gamma(w_4)$ 穿过三个因子会换号，所以它的共轭使命题中的三次单项式变号。对二元指标 $\{1,2\}$，取内部指标 $1$，只穿过另一个因子而得到同样的负号。又因为 $\gamma(w_j)^{-1}=2\gamma(w_j)$，有
$$
\Gamma_{\{2,3\}}^{-1}=-4\Gamma_{\{2,3\}},\qquad
\Gamma_{\{1,2\}}\Gamma_{\{2,3\}}^{-1}=-2\Gamma_{\{1,3\}}.
$$
后者无迹，可再用第一指标的共轭检验。因此所求混乘迹为零。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 因两组拼接 $(1,2,3,4)$ 与 $(3,4,1,2)$ 的符号都为正，$*w_{12}=w_{34}$、$*w_{34}=w_{12}$。此处 $n=2$，$i^{n^2}=i^4=1$，故 $\star_c=*$。因此和的本征值为 $+1$、差的本征值为 $-1$。二次是偶数，Clifford 算子保持原奇偶；用式 (26.1) 的右乘特征值读出，前者在 $\operatorname{End}(S^+)$ 中，后者在 $\operatorname{End}(S^-)$ 中。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** $V$ 的维数为 $6$，两份半自旋模各维数 $4$。同号两块需偶数次数，而中间次数 $3$ 为奇，所以
$$
\operatorname{End}(S^\pm)\simeq \bigwedge^0 V\oplus\bigwedge^2 V ,
$$
各维数 $1+15=16$。交叉块需奇数次数，按来源取中间半块：
$$
\operatorname{Hom}(S^+,S^-)\simeq\bigwedge^1V\oplus(\bigwedge^3 V)_+,\qquad
\operatorname{Hom}(S^-,S^+)\simeq\bigwedge^1V\oplus(\bigwedge^3 V)_- .
$$
两个中间半块各维数 $20/2=10$，交叉块各维数 $6+10=16$。特别是从负到正应取 $\star_c$ 的负本征空间，尽管目标是正半自旋模。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** 令 $A=q_j(\xi)$ 与 $\Pi_\sigma=(I+\sigma C)/2$。偶次使 $A$ 保持半自旋奇偶，且该限制的迹等于 $\operatorname{tr}(A\Pi_\sigma)$。它由全空间上 $A$ 与 $AC$ 的迹线性组合而成；前者在正次数 $j$，由 (26.2) 后者在正次数 $2n-j$。所以引理 26.1 让两个迹都为零。反之，顶次基外积映到 $\Omega=i^{-n}2^{-n}C$，其在两半上的限制是相反的非零标量，各自迹不为零；两半维数相同，正负两迹在整个 $S$ 上抵消。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 按 $1,u_1,u_2,u_1\wedge u_2$ 为序，$\Pi_+$ 保留第一个和最后一个向量，并杀掉中间的两个。$\gamma(u_1)=\varepsilon(u_1)$，所以 $\gamma(u_1)\Pi_+$ 将 $1$ 送到 $u_1$，其余三个送到零（特别是再重复楔乘 $u_1$ 得零）。$\gamma(\xi_1)=\iota(\xi_1)$，其与 $\Pi_+$ 的复合只将 $u_1\wedge u_2$ 送到 $u_2$，因为删除第一个因子的符号为正；其余三个均送到零。故两个算子都只从 $S^+$ 出发，像均在 $S^-$，两个非零像的系数都为 $+1$。

</div>

## 第二十七章

[返回章末习题](27_type_d4_triality_and_three_eight_dimensional_modules.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解 27.1。** 令 $T$ 为对权的变换，它将 $(\omega_1,\omega_3,\omega_4)$ 按此序循环，固定 $\omega_2$。用 $e_1=\omega_1,\ e_2=\omega_2-\omega_1,\ e_3=\omega_3+\omega_4-\omega_2,\ e_4=\omega_4-\omega_3$ 得
$$
T=\frac12\begin{pmatrix}
1&1&1&1\\
1&1&-1&-1\\
1&-1&1&-1\\
-1&1&1&-1
\end{pmatrix}.
$$
各列相减或相加，得到 $T\alpha_1=\alpha_3,\ T\alpha_2=\alpha_2,\ T\alpha_3=\alpha_4,\ T\alpha_4=\alpha_1$。简单根成基，所以这也再核对了阶为三。交换坐标并改符号的矩阵将每个 $e_j$ 送到某个 $\pm e_k$，而这里 $Te_1$ 有四个非零半整数坐标，故不是这种矩阵。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解 27.2。** 记该自然模等距变换为 $J$。它互换最后一组各向同性基向量，因 $b(u_4,\xi_4)=1$ 且两者自身平方均为零，确为等距；$J^2=I$。共轭 $\psi(X)=JXJ^{-1}$ 使 $H_4$ 变号而保持 $H_1,H_2,H_3$，所以对权作用为 $e_4\mapsto-e_4$，即 $\alpha_3,\alpha_4$ 互换而另外两根不动。它保存正根系，故扭转后最高权 $\omega_3,\omega_4$ 互换，交换 $S^-$ 与 $S^+$。自然模保持同构不仅因为最高权 $\omega_1$ 不动，也因为扭转的作用本身就是用 $J$ 在 $V$ 上共轭所得。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解 27.3。** 自然模的权为 $\pm e_k$，故 $B_V(H_i,H_j)=2\delta_{ij}$：$i=j$ 时有两个非零平方项，$i\ne j$ 时每个权最多只在一个坐标非零。半自旋模每条权的第 $i$ 坐标为 $\pm1/2$，共有八条，所以对角项为 $8/4=2$。若 $i\ne j$，指定这两个占用符号以后，其余两位置按既定整体奇偶恰有两种选择，故四种符号的乘积项互相抵消，非对角项为零。

各 $B_M$ 对括号不变，可由矩阵迹看出；其差 $D$ 在 Cartan 上已为零。不变性使不同权空间之间的配对只有权和为零时可能非零（用任意 Cartan 元做迹的伴随推移）；Cartan 与任何根空间的配对也为零。对一对反根向量，
$$
0=D([X_\alpha,X_{-\alpha}],H)
  =D(X_\alpha,[X_{-\alpha},H])
  =\alpha(H)D(X_\alpha,X_{-\alpha}).
$$
取 $\alpha(H)\ne0$，知这最后一种也消失。根空间与 Cartan 张成整个李代数，所以这三种形式确相同。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解 27.4。** 张量与内部同态的伴随给所求空间同构于 $\operatorname{Hom}_{\mathfrak g}(V,\operatorname{Hom}(S^+,S^-))$。按定理 26.2，在 $n=4$ 时内部同态为 $V\oplus\bigwedge^3V$。先证没有从 $\bigwedge^3V$ 到 $V$ 的非零等变映射：在正交归一基上，任选两个位置同时变号，是某个坐标平面旋转的指数，所以等变映射必须与它交换。三元楔积基向量 $w_J$ 与输出基向量 $w_l$ 的符号特征由指标集 $J$ 和 $\{l\}$ 决定。二者对称差大小为 $2$ 或 $4$；选择对称差内一个指标、外一个指标同时变号，两特征相反，故这一输出系数必须为零。对每个 $J,l$ 均如此。

由 $b$ 及其诱导的外幂配对，$V,\bigwedge^3V$ 自对偶，转置也给 $\operatorname{Hom}_{\mathfrak g}(V,\bigwedge^3V)=0$。于是只剩 $\operatorname{End}_{\mathfrak g}(V)\simeq\mathbb C$（Schur 引理）。Clifford 乘法等变，并将 $u_1\otimes1$ 送到非零的 $u_1\in S^-$，所以恰张成该一维空间。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解 27.5。** 简单根可取 $\alpha_i=e_i-e_{i+1}$（$1\le i\le n-1$）及 $\alpha_n=e_{n-1}+e_n$。分支节点为 $\alpha_{n-2}$，左右两条短臂各是一条边，第三条沿编号回到 $\alpha_1$，长度为 $n-3$。当 $n\ge5$ 时，第三条更长，任何图自同构都必须保持它，不能循环三臂。独立地，自然模维数为 $2n$，每个半自旋模维数为 $2^{n-1}$。在 $n=5$ 时 $16>10$，随后半自旋维数每增加一级翻倍、自然模只增加 $2$，所以所有 $n\ge5$ 均不相等。扭转不改变向量空间维数，因而也排除了轮换这三种表示的李代数自同构。

</div>


## 第二十八章

[返回章末习题](28_type_a_harish_chandra_isomorphism.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** 由 $ef=fe+h$ 得 $\pi(\Omega)=h^2/2+h$，故读在最高权上是 $a^2/2+a=((a+1)^2-1)/2$。若以 $s$ 记移过的坐标 $s=a+1$，那么 $\gamma(\Omega)(s)=(s^2-1)/2$。普通反射作用在 $s$ 上，送 $s$ 到 $-s$；换回 $a$ 就是 $a\mapsto-a-2$。反之，$a$ 与 $-a$ 的原投影值之差是 $2a$，不恒为零，例如 $a=1$ 即不同。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** 两个单根的 Dynkin 坐标分别是 $(2,-1),(-1,2)$，而 $\rho$ 的坐标为 $(1,1)$。因此
$$
s_1\mathbin{\cdot}(a,b)=(-a-2,\ a+b+1),\qquad
s_2\mathbin{\cdot}(a,b)=(a+b+1,\ -b-2).
$$
前一式从原权减 $(a+1)\alpha_1$，后一式减 $(b+1)\alpha_2$。取 $(a,b)=(2,1)$ 分别得到 $(-4,4)$ 和 $(4,-3)$，对应的非零最高权向量分别是 $f_1^3v_\lambda$、$f_2^2v_\lambda$。两次计算都从同一个原最高权向量出发，并不是对已经反射的权再用原来的幂数。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** 在三阶迹零坐标中 $\rho=(1,0,-1)$，故 $\lambda+\rho=(3,-1,-2)$、$\mu+\rho=(-1,3,-2)$。两者由置换交换头两个坐标，中心特征相同。若两个 Verma 模同构，则每个最高权都是另一模的一个权，即 $\lambda-\mu$、$\mu-\lambda$ 都是非负整数系数的单根和。由于单根线性独立，这是不可能的，除非 $\lambda=\mu$。本题两权明显不相等，因此中心特征相同不意味着同构。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** 展开 $e_2(t)^2$，其平方项之和是题目所给表达式，交叉项之和是 $2e_1(t)e_3(t)$。故在迹零超平面上所需多项式就是 $e_2(t)^2$。记 $e_2(X)$ 为矩阵特征多项式中的第二初等对称系数，则 $e_2(X)^2$ 是相应的具体共轭不变量。它的对称化给一个 PBW 次数为四的中心元，平移投影的最高次部分是所求表达式。事实上这里必有低阶项：此中心元作用在平凡表示上为零（所有四次乘积都杀死它），但最高次部分在 $\lambda+\rho=\rho=(1,0,-1)$ 处的值是 $1$。因此最高次部分不可能已经是全部。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 经 $\gamma$ 把同态搬到多项式代数 $\mathbb C[e_2,\ldots,e_n]$，得到各生成元的值 $c_2,\ldots,c_n$。取多项式
$$
z^n+\sum_{j=2}^n(-1)^j c_j z^{n-j}
$$
的全部根，按任意顺序排列为 $\nu$。根和为零且 $e_j(\nu)=c_j$，故给定同态就是在 $\nu$ 处对 $\gamma$ 的像求值。令 $\lambda=\nu-\rho$，命题 28.1 表明这就是 $M(\lambda)$ 的中心特征。要得到同一个同态，计算出的多项式必须相同，进而根的多重集相同；所以全部可取的权恰为 $w\nu-\rho$，其中 $w\in S_n$。

</div>

## 第二十九章

[返回章末习题](29_quadratic_cubic_casimirs_and_central_character_calculations.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 两权分别给 $(A,B)=(3,1),(1,3)$。二次式都是 $\frac23(9+3+1)-2=20/3$。三次式第一种是 $(3-1)(6+1)(3+2)/9=70/9$，第二种交换 $A,B$，只改变首因子符号而交换其他两因子，所以为 $-70/9$。故二次读数无法区分，三次读数可以。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** 当两项读数皆零，式 (29.4) 给 $z^3-z=z(z-1)(z+1)$。取三根排序，逐项减 $\rho=(1,0,-1)$ 后，把相邻坐标之差写成 Dynkin 坐标，所得六个权为
$$
(0,0),\ (-2,1),\ (1,-2),\ (-3,0),\ (0,-3),\ (-2,-2).
$$
例如排序 $(0,1,-1)$ 的相邻差是 $(-1,2)$，减去 $\rho$ 的 Dynkin 坐标 $(1,1)$ 得 $(-2,1)$。六项仅 $(0,0)$ 的两个坐标都是非负整数，所以只有它为支配整权。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** 此时 $A=0,B=3$，故 $\Omega$ 的读数是 $\tfrac23\cdot 9-2=4$，$C_3$ 的读数是 $(-3)\cdot3\cdot6/9=-6$。重建多项式为 $z^3-3z+2=(z-1)^2(z+2)$。移过的坐标多重集为 $\{1,1,-2\}$，恰有两根相同，只有 $3$ 种不同排列；对应的 Dynkin 坐标是 $(-1,2),(2,-4),(-4,-1)$。这里少掉三种，不是 Weyl 群缩小，而是有一个非平凡置换固定了移过的权。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 支配整时 $A,B$ 都是正整数，所以 $2A+B$ 与 $A+2B$ 均严格为正。三次式为零恰好要求 $A-B=0$，等价于 $a=b$。三阶自然基下的对偶最高权是 $-w_0\lambda$，其两个 Dynkin 坐标正好互换，故这个条件正是对偶不改最高权。离开支配区间，另外两因子也可能为零。例如 $(a,b)=(0,-3)$ 给 $(A,B)=(1,-2)$，有 $2A+B=0$ 却 $a\ne b$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** 两组移过的相邻差分别为 $(7,2,7)$、$(3,8,3)$，减去 $\rho$ 的 Dynkin 坐标 $(1,1,1)$ 得 $(6,1,6)$、$(2,7,2)$。两组坐标均成正负对，故 $p_3=0$。平方和分别为 $2(64+1)$、$2(49+16)$，同是 $130$。四阶的 $\rho=(3/2,1/2,-1/2,-3/2)$ 的平方和为 $5$，故二次读数均为 $125$。但是 $p_4$ 分别为 $2(4096+1)=8194$ 与 $2(2401+256)=5314$。第二十八章保证 $p_4$ 是某个中心元的完整平移投影：先对称化 $\operatorname{tr}(X^4)$，再用降次补偿去掉投影的低次部分。这个中心元区分两者；仅凭最高符号不应直接把它认作未作修正的四次对称化。

</div>


## 第三十章

[返回章末习题](30_rank_one_category_o_quiver_and_morita_presentation.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解。** 由 $ba=0$，$a^2,b^2$ 又因端点不合而为零，所以两条箭头相乘只可能留下 $ab$。$ab$ 与 $a,b,ab$ 的任何再乘积都为零：端点不合时直接为零，其余含有 $ba$。故 $J^2=\mathbb C ab\ne0$，$J^3=0$。对易于 $e_+$ 及 $e_-$ 意味着送各直和分量回自身，因此消掉两条混合方向 $a,b$，元素只能为 $\lambda e_++\eta e_-+\nu ab$。左乘、右乘 $a$ 分别给 $\eta a,\lambda a$，所以中心元素必须有 $\lambda=\eta$；此时也对易于 $b$，且 $ab$ 本身与两个幂等元和两条箭头都对易。故中心是 $\mathbb C(e_++e_-)\oplus\mathbb C ab$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解。** 对 $P_+$，正顶点由 $\operatorname{id}_{P_+}$ 张成，负顶点由 $b$ 张成。右乘 $a$ 时 $ba=0$，右乘 $b$ 时 $\operatorname{id}_{P_+} b=b$，故 $u=0,v=1$。对 $P_-$，正顶点由 $a$ 张成，负顶点依次以 $e_-,ab$ 为基。计算 $e_-a=a$、$(ab)a=0$、$ab=ab$（最后一次是正顶点基 $a$ 右乘 $b$），故
$$
u=\begin{pmatrix}1&0\end{pmatrix},
\qquad
v=\begin{pmatrix}0\\1\end{pmatrix}.
$$
因此 $uv=0$，但 $vu$ 把第一条负顶点基向量送到第二条，并不为零。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解。** 两个顶点都一维时，标量 $u,v$ 的乘积为零，故至少一条箭头为零。若两条都零，就是两个简单右模的直和，对应 $L_+\oplus L_-$。若 $u=0,v\ne0$，缩放负顶点基可令 $v=1$，这是练习 30.2 中的 $\mathsf F(P_+)$；负顶点构成子模 $L_-$，商为 $L_+$。若 $u\ne0,v=0$，可令 $u=1$，正顶点成为子模，商为负顶点。具体地，$\mathsf F(a i(L_-))$ 是 $\mathsf F(P_-)$ 负顶点中的 $\mathbb Cab$：把 $P_-\to L_-$ 的 $q$ 复合 $a i$，就是 $ab$。商去它以后保留负顶点的 $e_-$ 和正顶点的 $a$，$u(e_-)=a$ 而 $v(a)=ab$ 已消失，故对应 $P_-/a i(L_-)$。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解。** $J$ 是双边理想，因为与顶点或任何路径相乘仍落在箭头及正长度路径的张成中。对非零简单右模 $V$，$VJ$ 是子模，因此为零或为 $V$。若为 $V$，则 $V=VJ^3=0$，矛盾，所以 $J$ 作用为零。商 $E/J$ 由两个正交且和为单位的幂等元张成，同构于 $\mathbb C\times\mathbb C$。任何该商的右模按两个幂等元直和分解；简单时恰有一部分非零且只可是一维，否则任一非零真子空间都是子模。因此恰有两个简单模，对应每个顶点单独取一维。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解。** 给正顶点基 $p_1,p_2$，负顶点基 $n_1,n_2,n_3$。映射只把 $n_1$ 送到 $p_1$，再把 $p_1$ 送到 $n_2$，其余相应基向量均送零。特别地 $u(v(p_1))=u(n_2)=0$，另一个正顶点基向量也被 $uv$ 杀掉。取 $(\mathbb C p_1,\operatorname{span}\{n_1,n_2\})$，其箭头矩阵就是练习 30.2 的 $\mathsf F(P_-)$；另外两个箭头不连通的直和分量 $(\mathbb C p_2,0)$、$(0,\mathbb C n_3)$ 分别是两个简单模。故所得对象对应 $P_-\oplus L_+\oplus L_-$。

</div>

## 第三十一章

[返回章末习题](31_rank_one_category_o_projective_resolutions_and_yoneda_products.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解。** 在 $\mathsf F(P_+)$ 的正、负顶点用 $\operatorname{id}_{P_+},b$，在 $\mathsf F(P_-)$ 的正、负顶点用 $a$ 与 $(e_-,ab)$。后复合 $a$ 在正顶点是恒等系数，在负顶点把 $b$ 送到 $ab$，故 $a_+=1$、$a_-=(0,1)^{\mathsf T}$。后复合 $b$ 在正顶点把 $a$ 送到零，在负顶点把 $e_-$ 送到 $b$、把 $ab$ 送到零，故 $b_+=0$、$b_-=(1,0)$。两个分量复合皆零；$\ker b$ 的正顶点是全部一维，负顶点是第二条坐标线，正好分别是 $a$ 的两个像。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解。** $\operatorname{Hom}(P_+,P_+)=\mathbb C\operatorname{id}_{P_+}$，$\operatorname{Hom}(P_-,P_+)=\mathbb Cb$。对 $L_-$ 作源，差映射 $a^\ast$ 送 $b$ 到 $ba=0$，所以零次由 $b$ 给类（一开始把 $b$ 沿 $q$ 下降即为 $i:L_-\to P_+$），一次由 $\operatorname{id}_{P_+}$ 给类，其余全零。对 $L_+$ 作源，第一差映射将 $\operatorname{id}_{P_+}$ 送到 $b$，是同构；第二差映射仍为零，故只在二次有一维，由最后的 $\operatorname{id}_{P_+}$ 给类。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解。** 两个 Hom 分别用 $\mathbb Ca$ 与 $\mathbb Ce_-\oplus\mathbb C ab$ 表示。预复合 $a$ 给 $(s,t)\mapsto s$，预复合 $b$ 给 $r\mapsto(0,r)$，因为 $(ab)a=0$、$ab$ 是非零回路。以 $L_-$ 为源，零次的核是一维，由 $ab$ 给出，一次为零；以 $L_+$ 为源，三项复形正合，各次皆零。更高项从消解长度也为零。于是两种简单源的 $\operatorname{Ext}^1(-,P_-)$ 都为零，由长度归纳对任意源仍为零。给定单态射 $X\hookrightarrow Y$ 与 $X\to P_-$，沿此箭头推送 $0\to X\to Y\to Y/X\to0$，所得以 $P_-$ 为核的扩张为零，故有回缩到 $P_-$ 的箭头。把它与 $Y$ 到推送中间对象的箭头复合，即给所需延拓，因此 $P_-$ 内射。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解。** 由 $ab=a i q$，它的像是 $a i(L_-)$，核是 $\ker q=a(P_+)$，故
$$
0\to P_+\xrightarrow a P_-\xrightarrow{ab}P_-\to N\to0
$$
正合且各项投射。靶为 $L_+$ 时，前两份 $P_-$ 的 Hom 都为零，最末 $P_+$ 的 Hom 一维，故 $\operatorname{Ext}^2(N,L_+)\cong\mathbb C$。靶为 $L_-$ 时，前两项 Hom 都是由 $q$ 生成的一维空间，差映射预复合 $ab$ 后为 $q a i q=0$；第三项 Hom 为零，故 $\operatorname{Ext}^1(N,L_-)\cong\mathbb C$。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解。** 顶点依次记为两个简单模的恒等，度一箭头为 $\alpha:+\to-$、$\beta:-\to+$。乘法按先右后左，命题 31.3 给 $\alpha\beta=0$、$\beta\alpha\ne0$。余下度二只有这条回路，长度大于二的路径均含 $\alpha\beta$，故这就是全部关系，维数为五。端代数 $E$ 的关系 $ba=0$ 落在正顶点，Ext 的关系 $\alpha\beta=0$ 落在负顶点。若固定两个顶点，非零箭头分别只能送到同方向箭头的非零倍数，会将 $ba$ 送到非零的 $\beta\alpha$，所以不可能。交换顶点并令 $a\mapsto\beta,b\mapsto\alpha$，就把关系和非零回路都对齐，且保持路径长度分次，得到同构。

</div>


## 第三十二章

[返回第三十二章](32_contravariant_forms_and_all_mixed_root_singular_vectors.md)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 因为 $\tau(x)=e_1$，配对就是 $e_1^j x^j v$ 的最高权系数。一次作用乘 $j(A-j+1)$ 并降幂一次，逐次做得
$$
 S_\lambda(x^jv,x^jv)=j!\prod_{\ell=0}^{j-1}(A-\ell).
$$
若 $j>0$，零点恰为 $A=0,\ldots,j-1$；$j=0$ 则配对为一。权差 $(j,0)$ 的 PBW 单项式若含 $y$ 或 $z$ 就会有正的第二权差，所以只能是 $x^j$，不能靠第二条同权路径抵消。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 先作用 $e_1$ 得 $e_1xyv=(A+1)yv$、$e_1zv=-yv$，再作用 $e_2$ 分别得 $(A+1)Bv,-Bv$。另 $\tau(z)=E_{13}$，$[E_{13},z]=h_1+h_2$，故
$$
 G=\begin{pmatrix}B(A+1)&-B\\-B&A+B\end{pmatrix},
 \qquad \det G=AB(A+B+1).
$$
单看 $e_1,e_2$ 同时取核，所得奇异条件只有 $A+B+1=0$。但 $A=0$ 时，$xv$ 已经是上一层的奇异向量，其后裔 $yxv=(xy+z)v$ 在本层；$B=0$ 时类似，$yv$ 的后裔 $xyv$ 在本层。这些真子模中的后裔未必在本层本身就是奇异向量，仍必须在反变形式的核中，所以多出 $A,B$ 两因子。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** (32.3) 的系数为 $1,1,-1/4$，故 $w_2=(x^2y^2+xzy-z^2/4)v$。由 (32.2)，三项在 $e_1$ 下分别给 $xy^2v$、$(-xy^2-zy/2)v$、$zyv/2$，相加为零。三项在 $e_2$ 下分别给 $-x^2yv$、$(x^2y+xz/2)v$、$-xzv/2$，同样为零。$A=-1/2$、$B=1/2$ 都不是非负整数，故两个单根链没有奇异向量，出现的是纯混合根抵消。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 当 $A=-1$，对 $j\ge1$，下降乘积 $(A+1)_{\underline j}$ 含零，所以 $w_m=x^m(y^mv)$；因 $B=m-1$，这是第二根奇异向量的后裔。若 $A=m-1$，由 $yx^a=x^a y+a x^{a-1}z$ 及 $z$ 的中心性，对 $c$ 归纳得
$$
 y^c x^a=\sum_{j=0}^{\min(a,c)}
  \binom cj a_{\underline j} x^{a-j}z^j y^{c-j}.
$$
归纳一步是将 $y$ 越过 $x^{a-j}$，两组系数用 Pascal 恒等式合并。取 $c=a=m$ 即是 (32.3)，故 $w_m=y^m(x^mv)$；第一根的奇异向量是 $x^mv$。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 对角元在转置下不变，所以反变性已经迫使 $S(v,b)=0$ 对每个非最高权的权向量 $b$ 成立；再用归一 $S(v,v)=1$，可知 $S(v,-)$ 只能取最高权系数。把任意 $uv$ 中的 $u$ 转到右侧便得到 (32.1)，所以形式唯一。在 $(A,B)=(0,-1)$ 时，前题矩阵变为 $\left(\begin{smallmatrix}-1&1\\1&-1\end{smallmatrix}\right)$，根基由 $xyv+zv=yxv$ 张成。它恰是 $xv$ 的一个 $y$ 后裔，已落在第一根的真子模中；不能按两条相遇的直线把它重复算作两个独立向量。

</div>

## 第三十三章

[返回第三十三章](33_rank_two_shapovalov_determinant_and_reducibility.md)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** $C_{2,1}=(2!\,0!\,1!)(1!\,1!\,0!)=2$。第一根有 $m=1,2$ 两项，指数分别是 $P(1,1)=2,P(0,1)=1$；第二根只有 $m=1$，指数 $P(2,0)=1$。混合根只有 $m=1$，指数为 $P(1,0)=1$，故
$$
 D_{2,1}=2A^2(A-1)B(A+B+1).
$$
沿 $A=0$，$xv$ 生成的 Verma 子模在权差 $(2,1)$ 有两条独立后裔，具体是再下降权差 $(1,1)$ 的两条 PBW 路径，所以这一线至少贡献二；次数比较证明不会再多。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 权空间维数 $P(3,3)=4$。$A+B=0$ 恰是混合根 $m=2$ 的直线，第一、第二根因非整数而不出现，也不在混合根 $m=1,3$ 的直线上。$w_2$ 的子模在目标权处有 $P(1,1)=2$ 个独立向量，因此核至少二维。沿横截方向，(33.2) 的消失阶数正好二，若核有三维则用引理 33.1 的一变量证明得到至少三阶，矛盾。故根基二维，秩为二。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 此层行列式为 $AB(A+B+1)$，路径上等于 $t(-1+t)(2t)$，所以在零处消失二阶。而 $t=0$ 的矩阵为 $\left(\begin{smallmatrix}-1&1\\1&-1\end{smallmatrix}\right)$，只有一条核方向 $(1,1)$。两条因子直线同时命中并不保证它们带来不同的核向量：这个例子里混合奇异线恰是简单根子模的后裔。从一变量角度看，一个核方向的恢复也可以要到二阶，消失阶数只给核维数上界。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 三个 PBW 三元组为 $(3,0,2),(2,1,1),(1,2,0)$，阶乘积是 $12\cdot2\cdot2=48$。其中第一根、第二根与混合根的总次数分别为 $3+2+1=6$、$2+1+0=3$、$0+1+2=3$，所以最高齐次部是 $48A^6 B^3(A+B)^3$。从 (33.2) 算指数也依次是 $3+2+1=6$、$2+1=3$、$2+1=3$。每个基元长度为 $5,4,3$，加起来同样是最高齐次部的总次数 $12$。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 由于 $A,B$ 非整数，唯一可出现的因子来自 $A+B+2=m$。若 $p<m$ 或 $q<m$，该权没有相应后裔，且行列式在该点非零。若 $p,q\ge m$，$w_m$ 的子模贡献 $P(p-m,q-m)$ 维核；由这一条线横切的行列式消失阶数，核不能更大。因此各权的根基都恰等于该 Verma 子模在相应权的部分。商模的重数是
$$
 P(p,q)-P(p-m,q-m)=\min\{m,\min(p,q)+1\}
 \qquad(p,q\ge0).
$$
右式在原权空间维数小于 $m$ 时与它相同，达到 $m$ 后便固定为 $m$；它没有将深处权空间误作一律一维。

</div>


## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

三个指数依次为 $0,2,5$。$J^0$ 为全三维；$J^1,J^2$ 由后两个基元张成，均为二维；$J^3,J^4,J^5$ 只保留末基元，均为一维；$J^6=0$。所以正层维数之和为 $2+2+1+1+1=7$，与 $\det\mathcal G=t^7$ 的赋值吻合。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

减第一行于第二行，再把第二列减去第一列，得到 $\operatorname{diag}(t,t^3)$，故指数是 $1,3$，$J^2,J^3$ 都是一维。凭原坐标求方向时，对向量 $(a(t),b(t))$，两个配对是 $t(a+b)$ 和 $t(a+b)+t^3b$。它们要被 $t^2$ 整除，必须有 $a(0)+b(0)=0$。而 $(1,-1)$ 的两个配对分别为 $0,-t^3$，直接给出三阶的提升。因此两级都是特殊纤维中由 $(1,-1)$ 张成的同一条线，$J^4=0$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

式 (34.3) 中只有 $\ell=3$ 可使因子消失，且该因子是 $t^2$。当 $n=3$ 时因子只到 $\ell=2$，指数为零；$n=4$、$n=8$ 都恰有这一因子，指数各是二。于是 $J^1=J^2$ 恰为 $f^4v$ 开始的链，$J^3=0$。不可约商是 $J^0/J^1$，基为 $v,fv,f^2v,f^3v$ 的四个类；它同样等于 $J^0/J^2$，不是 $J^1/J^2$，后者在此例为零。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

令 $e_1,e_2,e_3$ 为两矩阵所用的标准基。两者在 $J^1$ 均给出 $\langle e_2,e_3\rangle$，且 $J^4$ 都为零。对于指数 $0,1,3$ 的第一个模型，$J^2=J^3=\langle e_3\rangle$。对于指数 $0,2,2$ 的第二个模型，$J^2=\langle e_2,e_3\rangle$、$J^3=0$。它们的正层维数和同为四，却有不同的中间层，因此行列式与特殊纤维矩阵合在一起仍不确定过滤。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

使用引理 34.1 中将格配对对角化的左右两组基。将其基变换矩阵中的级数同样替换为 $t=\phi(s)$，行列式单位仍为单位，且约化到 $s=0$ 的基变换，正是原来约化到 $t=0$ 的基变换。左基中第 $i$ 个基元的配对指数由 $\nu_i$ 变为 $\operatorname{ord}_s\phi(s)^{\nu_i}=e\nu_i$。故新第 $j$ 层由 $e\nu_i\ge j$ 的旧特殊基元张成；这等价于 $\nu_i\ge \lceil j/e\rceil$，就是旧层的定义。$j=0$ 时两侧仍是整个特殊纤维。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

三个读数分别是 $A_0+1=0$、$B_0+1=0$、$A_0+B_0+2=0$，没有一个为正整数。行列式 (33.2) 的因子只从根次数 $m=1$ 起计，因而没有哪一个因子的常数项为零。每一权的行列式在 $t=0$ 都是单位；由 (35.1) 所有正层重数之和为零，故 $J^1$ 及以后各层都为零。三个读数为零并不是三条已存在的奇异线相会，因为这里没有读数为零的奇异线。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

$(p,q)=(2,1)$ 给 $P(2,1)=2$，这整个二重权空间都在 $J^1$，因为特殊纤维的简单商是平凡模。根读数为 $(1,1,2)$，故 (35.1) 的三个贡献为 $P(1,1)=2$、$P(2,0)=1$ 和 $P(0,-1)=0$，总和三。两个指数都至少一，总和为三，只能是 $1,2$。于是 $\dim J^1_\beta=2$，$\dim J^2_\beta=1$，$J^3_\beta=0$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

在 (35.3) 代入 $A=B=t$，先将第零列加上二倍第一列，得列向量
$$
 G(t)(1,2,0)^\mathsf T=(4t^2(t^2-1),\,2t^2,\,-4t^2)^\mathsf T .
$$
它并不被 $t^3$ 整除。再减去 $t$ 倍第二列，得到
$$
 G(t)(1,2,-t)^\mathsf T=(4t^3(t-1),\,4t^3,\,-8t^3)^\mathsf T .
$$
矩阵对称，故这个列向量逐项至少三阶就是左配对也至少三阶。这次减法没有改变参数为零处的向量，却得到合法的三阶提升，故约化的 $q_0+2q_1$ 在 $J^3_\beta$ 中。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

两个简单根读数 $3/2,1/2$ 均非整数，只有混合根读数 $2$ 对行列式有贡献。在 $4\theta$ 处，权空间维数为 $P(4,4)=5$；混合根奇异向量 $w_2$ 的子模在此有 $P(2,2)=3$ 个独立方向。横截时行列式赋值为三，且 $J^1_\beta$ 含这三维，因此 $J^1_\beta$ 恰为它，$J^2_\beta=0$。

弯曲路径满足 $A+B=t^2$，故混合根因子赋值变为二，其指数仍为三，合计六。特殊纤维未改，$J^1_\beta$ 仍是同一个三维空间。按 (32.3) 取参数版 $w_2(t)$，其系数是 $A$ 的多项式，$e_1$ 杀掉它，$e_2$ 的所有系数都含 $A+B$。因此模 $t^2$ 时它被正根代数杀掉。在它自己的权上，任一 PBW 负根基元转置后是正次数的正根单项式，从而与 $w_2(t)$ 的配对模 $t^2$ 为零；异权自动正交。反变性又使其各个负根后裔同样零配对模 $t^2$。三个独立的特殊化方向因此都在 $J^2_\beta$。总赋值六已经由两层三维用尽，所以 $J^2_\beta=J^1_\beta$ 且 $J^3_\beta=0$。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

读数依次为 $2,1,3$，三个最高权下移量分别为 $2\alpha_1,\alpha_2,3\theta$。因此在同一权下降量 $(3,3)$，三个贡献依次为 $P(1,3)=2,\ P(3,2)=3,\ P(0,0)=1$，其和为六。这是各过滤层的重数**相加**，同一方向在多层出现时要多算。原 Verma 模的这一个权空间自身只有 $P(3,3)=4$ 维，三个特征标在这一权贡献六维，不可能是它的任何一个子模（尤其 $J^1$）中的直和分解。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 标准矩阵为
$$
 E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
 F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\quad
 H=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$
迹配对使 $E,F,H$ 的对偶分别为 $F,E,H/2$。自然模上的 Casimir 是
$$
 EF+FE+H^2/2=I+I/2=(3/2)I,
$$
和最高权标签一的标量 $1\cdot3/2$ 一致。由于 $b(E)=(2,0)^t,b(F)=(0,1)^t,b(H)=(1,-2)^t$，有
$$
 \sum_i\rho(T_i)b(T^i)
   =E b(F)+F b(E)+\tfrac12 H b(H)
   =(1,0)^t+(0,2)^t+(1/2,1)^t=(3/2)v.
$$
乘 $C_V^{-1}=(2/3)I$ 后得到恰好是 $v$ 本身，符合 (36.6)。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 伴随作用为 $\rho(x)y=[x,y]$。对线性映射 $D$，一次闭链条件是
$$
 (dD)(x,y)=[x,Dy]-[y,Dx]-D[x,y]=0.
$$
右端正是导子恒等式的差。伴随模没有不变向量，因为中心为零（若矩阵与全部迹零对角元和非对角矩阵单位交换，则它是标量迹零矩阵，只能为零）。由第六章伴随模 Casimir 的标量为 $2n$（亦可把第六章练习 6.5 的公式限制在迹零矩阵上）。故 (36.6) 给
$$
 u=\frac1{2n}\sum_i[T_i,D(T^i)],\qquad D(x)=[x,u].
$$
所以按常见内导子记号 $D=\operatorname{ad}_{-u}$。这给出内导子对应矩阵的一条明确计算公式，不仅是存在性。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 平凡二维直和上的 Casimir 为零；$\operatorname{Sym}^3(\mathbb C^2)$ 的最高权标签为三，所以 Casimir 为 $3(3+2)/2=15/2$。非平凡部分的全部上同调由定理 36.2 消去。平凡部分为两个标量复形的直和，由本章计算，$\mathfrak{sl}_2$ 的标量上同调仅在次数零和三各有一维。因此 $H^0,H^3$ 各为二维，其他次数（含一、二及大于三）全为零。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** $\chi$ 对后两个自变量交错，是括号的反对称性；对第一、二变量，$B(y,[x,z])=B([y,x],z)=-B([x,y],z)=-B(x,[y,z])$，故全部交错。对 $x,y,z,w$，由 (36.1) 平凡系数微分的六项及 $B$ 的对称性，
$$
 \begin{aligned}
 d\chi(x,y,z,w)
 =-2\big(&B([x,y],[z,w])-B([x,z],[y,w])\\
         &+B([x,w],[y,z])\big).
 \end{aligned}
$$
括号内由不变性等于
$$
 B(x,[y,[z,w]]-[z,[y,w]]+[w,[y,z]])=0
$$
（Jacobi 恒等式）。所以 $\chi$ 闭合。对迹零矩阵中左上二阶块的 $\mathfrak{sl}_2$，限制的三次形式满足 $\chi(H,E,F)=\operatorname{tr}(H^2)=2\ne0$。三次标量上同调在 $\mathfrak{sl}_2$ 中为一维且没有非零三次余边界，所以此限制不是余边界。限制上链保持微分；假如 $\chi$ 在 $\mathfrak{sl}_n$ 上是余边界，其限制也必为余边界，矛盾。故 $[\chi]\ne0$。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 这里只有一个基 $x$，也以 $x$ 为 $B$ 的对偶，所以 $C_V=\rho(x)^2=0$。上链只有两个非零次数，其微分
$$
 \mathbb C^2\xrightarrow{N}\mathbb C^2,\qquad
 N=\begin{pmatrix}0&1\\0&0\end{pmatrix}.
$$
因此 $H^0=\ker N=\mathbb Ce_1$，$H^1=\mathbb C^2/N\mathbb C^2$ 由 $e_2$ 的类生成。$s:C^1\to C^0$ 也由 $N$ 表示，在两个次数上的 $ds+sd$ 于是都是 $N^2=0=C_V$，定理不失效；只是 Casimir 不可逆，无法归一化成收缩同伦。这显示非退化配对本身不足以保证所有系数的上同调消失。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 取 $\lambda:\mathfrak{sl}_2\to\mathbb C$ 满足
$$
 \lambda(H)=-3,\quad \lambda(E)=-2,\quad \lambda(F)=-3.
$$
那么 $d\lambda(E,F)=-\lambda(H)=3$，$d\lambda(H,E)=-2\lambda(E)=4$，$d\lambda(H,F)=2\lambda(F)=-6$，故 $d\lambda=c$。在由给定 $c$ 产生的模型中标准线性截面为 $s(x)=(x,0)$；改为 $s-\lambda$（把 $\lambda(x)$ 看作中心分量）后括号缺陷为 $c-d\lambda=0$。因此裂开截面在 $E,F,H$ 上分别为 $(E,2),(F,3),(H,3)$。任何另一裂开截面与其差为平凡系数的一次闭链，而这只能为零（$\mathfrak{sl}_2$ 完满），故截面唯一。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 由 $dt(x,y)=x\,t(y)-y\,t(x)-t([x,y])$，并用 $E e_1=0,F e_1=e_2,H e_1=e_1$，得到
$$
 \begin{aligned}
 dt(E,F)&=-F e_1-t(H)=-e_2,\\
 dt(H,E)&=H e_1-t(2E)=-e_1,\\
 dt(H,F)&=H t(F)-F t(H)-t(-2F)=0 .
 \end{aligned}
$$
给定扩张的缺陷是 $c=dt$，把截面 $s(x)=(x,0)$ 改成 $s'(x)=(x,-t(x))$，缺陷由 (37.4) 变为零。这给裂开截面 $s'(E)=(E,-e_1),s'(F)=(F,0),s'(H)=(H,0)$。例如 $[s'(E),s'(F)]_c=(H,F e_1-e_2)=(H,0)=s'(H)$，其余两对同理由缺陷为零保证。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** $b(E)=2e_1,b(F)=e_2,b(H)=e_1-2e_2$。因此截面分别给
$$
 (E,2e_1),\quad(F,e_2),\quad(H,e_1-2e_2).
$$
这是零次向量 $u$ 的余边界 $b=du$，所以一次闭合，确为 Lie 代数截面。令 $w=-e_1-2e_2$，则 $F_w(x,v)=(x,v-xw)$，标准截面 $(x,0)$ 的像恰为 $(x,xu)$，即前述截面。由于自然模没有非零不变向量，实现该次映射的 $w$ 唯一。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 交换 Lie 代数与平凡系数的上链微分恒为零，所以给定交错型 $c$ 是闭链，且因 $c(e_1,e_2)=1$ 非零，它绝不可能是余边界。由定理 37.3，扩张不裂开。若令 $z$ 为一维理想的基向量，提升 $e_1,e_2$ 后的唯一非零基础括号为 $[e_1,e_2]=z$，而 $z$ 中心，这正是三维 Heisenberg Lie 代数。Whitehead 引理的商代数要求为复半单（本章证明了 $\mathfrak{sl}_n$），此处非零交换代数不满足条件，所以不矛盾。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 由定理 37.2 的二次消失与定理 37.3，至少存在一个 Lie 代数截面。固定它以识别半直积，所有截面与它的差恰是一阶闭链。一次消失给
$$
 Z^1(\mathfrak g,V)=B^1(\mathfrak g,V)
  =\{x\mapsto\rho(x)u:u\in V\}.
$$
右侧是线性映射 $V\to C^1(\mathfrak g,V)$ 的像，核为不变向量空间，故维数为 $m-q$。在固定一个截面之后，截面集合成为该线性空间的仿射平移。任意 $F_w$ 对所选截面的变化为 $x\mapsto-\rho(x)w$，故恰在 $w\in V^\mathfrak g$ 时固定该截面。于是从理想中来的这些自同构的作用是传递的，稳定条件与不变向量空间完全一致。

</div>

## 第三十八章　矩形中的分拆怎样数出 sl₂ 的对称复合

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

$m=1$ 时，可用的分拆只含一个部分，$r=0,\ldots,d$ 每次恰有一个（$r=0$ 为空分拆）。$d=1$ 时，分拆只有一行行相同的单格，$r=0,\ldots,m$ 也各一个。因此在非负权区间只有 $r=0$ 的差为一。两个分解分别是 $V_d$ 与 $V_m$；若 $m=0$，只有空积和权零，得到 $V_0$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

最高权为八，只需看 $r=0,1,2,3,4$。每个部分至多二，且此时最多不超过四个部分，所以分拆个数依次为 $1,1,2,2,3$，对应可用零个、一个或两个二的选择。差依次为 $1,0,1,0,1$，故分解为 $V_8\oplus V_4\oplus V_0$。维数为 $9+5+1=15$，也等于三维空间的四次对称幂维数 $\binom64=15$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

对称平方公式在 $d=3$ 时给 $V_6\oplus V_2$，维数七加三为十。$V_3$ 的权为 $3,1,-1,-3$，外平方用不同基元两两配对，权依次为 $4,2,0,0,-2,-4$。其中权 $4,2,0,-2,-4$ 各一份构成 $V_4$ 的权列，剩一个零权，故外平方是 $V_4\oplus V_0$，维数五加一为六。两份总维数十六，与张量平方维数一致。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

Hermite 互易给 $\operatorname{Sym}^5(V_2)\cong\operatorname{Sym}^2(V_5)$。用对称平方公式取 $j=0,1,2$，直接得到 $V_{10}\oplus V_6\oplus V_2$，维数为 $11+7+3=21$。原来的模是三维空间的五次对称幂，维数 $\binom75=21$；换过来是六维空间的二次对称幂，维数 $\binom72=21$。这避免逐个构造原来五个因子的权基。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

在次数 $m$ 中最高权为 $2m$，零最高权的重数要取 $r=m$ 的差。对 $r=m,m-1$，每部分至多二、长度至多 $m$ 的分拆数为 $\lfloor r/2\rfloor+1$，所以差在 $m$ 偶数时为一，奇数时为零，常数层也为一。令 $\delta=v_0v_2-v_1^2$。因为 $ev_0=0,ev_1=v_0,ev_2=2v_1$，有 $e\delta=2v_0v_1-2v_1v_0=0$；用 $fv_0=2v_1,fv_1=v_2,fv_2=0$ 同样得到 $f\delta=0$。两项权都为零，故 $h$ 也杀掉 $\delta$。每个 $\delta^j$ 非零（这些 $v_i$ 是独立生成元），恰张成次数 $2j$ 的唯一不变方向，故不变量环为 $\mathbb C[\delta]$。

</div>

## 第三十九章　二元形式的显式最高向量与对合微分

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

$r$ 可取零或一。最高向量依次为 $x_1x_2^2$（权三）和 $(x_1y_2-y_1x_2)x_2$（权一）。由显式构造分别生成 $V_3,V_1$，所以是 $V_3\oplus V_1$。两分量维数四、二，和为六，与 $2\cdot3$ 一致。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

因为第一因子 $x^2$ 不含 $y$，每次只剩用第一组 $x$ 与第二组 $y$ 求导的项。第一次给 $2x\cdot3y^2=6xy^2$，是三次形式；第二次给 $2\cdot6y=12y$，是一次形式。相应目标最高权为 $2+3-2=3$ 与 $2+3-4=1$。算出的向量本身不必是最高向量，例如 $xy^2$ 只是三次模中的一个权向量。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

三个分量 $V_4,V_2,V_0$ 分别对应 $r=0,1,2$。交换作用在这三份上依次为 $+1,-1,+1$，故对称部分为 $V_4\oplus V_0$，反对称部分为 $V_2$。由于第一因子 $x^2$ 不含 $y$，$\mathcal T_2(x^2,y^2)=2\cdot2=4$；换因子会令 $\Omega$ 变号，但平方不变，所以这个二阶算子对称。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

$e(x_1y_2)=x_1x_2=e(y_1x_2)$，$f(x_1y_2)=y_1y_2=f(y_1x_2)$，而两项都具有总权零，所以三个算子都杀掉 $D$。因此 $f^N$ 只作用在 $x_1^{a-r}x_2^{b-r}$ 上。在 $f^N$ 的二项式展开中，除非第一组导数取 $a-r$ 次、第二组取 $b-r$ 次，否则某组导数会超过其 $x$ 指数。唯一存留项的系数是 $\binom{N}{a-r}(a-r)!(b-r)!=N!$，给出题设向量，确为非零。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

展开
$$
D^2=x_1^2y_2^2-2x_1y_1x_2y_2+y_1^2x_2^2.
$$
在 $\Omega^2$ 中，平方的两端分别对首尾两项各贡献四，中间混合偏导的系数 $-2$ 乘 $D^2$ 中间项的系数 $-2$ 也贡献四；其他配对全部为零。所以总数是十二，亦等于 $(2!)^2\binom32=12$。若只拿一个纯单项式 $x_1^2y_2^2$ 作输入，只有一种偏导项存留，只得四；它不是所选嵌入下的最高向量 $D^2$。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

$\beta=(3,-1,-2)=3\alpha_1+2\alpha_2$。按依次使用 $\alpha_1,\alpha_2,\alpha_1+\alpha_2$ 的份数记录，三种方案是 $(3,2,0),(2,1,1),(1,0,2)$。第二个向量 $(1,2,-2)$ 的坐标和为 $1$，而每一条正根的坐标和都为零，非负整数和也必为零，所以没有分拆。只看首、末坐标的符号未先保证它在根格中，不能用 (40.3) 判非零。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

平移权为 $\lambda+\rho=(d+2,1,0)$、$\mu+\rho=(a+2,b+1,c)$。因 $a+2\ge2$，第一坐标必取 $d+2$；第三坐标可以取零，且当 $c\ge1$ 时也可以取一。第一种是恒等置换，$s=d-a=b+c$、$t=c$，故贡献 $c+1$。第二种是交换后两坐标，$s=b+c$、$t=c-1$，故贡献为 $-c$；若 $c=0$，该项没有贡献。这两个情形都得到总重数一。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

$\lambda+\rho=(6,3,0)$。对 $(2,2,2)$，平移后为 $(4,3,2)$。第一坐标必须至少为四，迫使取六；末坐标必须至多为二，迫使取零。故只有恒等项，$s=6-4=2,\ t=2-0=2$，得重数三。对 $(4,2,0)$ 本身，平移后为 $(6,3,0)$，首、末筛同样只给恒等项。这次减差为零，$K_3(0)=1$，得最高权重数一。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

若总和不同，两项都不在根格中，故重数为零。若 $u+v=a+b$，唯一正根是 $\varepsilon_1-\varepsilon_2$，其非负整数倍的分拆数均为一。恒等项的根系数是 $(a+1)-(u+1)=a-u$；换位项的根系数是 $b-(u+1)=b-u-1$，带负号。所以重数为 $\mathbf1_{u\le a}-\mathbf1_{u\le b-1}$，在整区间 $b\le u\le a$ 内为一，余处为零。因已固定总和，$v$ 由 $u$ 决定。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

设 $\delta=(1,\ldots,1)$，每个 $w$ 都固定 $\delta$，所以
$$
w(\lambda+c\delta+\rho)-(\mu+c\delta+\rho)
=w(\lambda+\rho)-(\mu+\rho).
$$
各项的符号与分拆数分别不变。表示上，乘 $\det^c$ 会把每个对角权都加上 $c\delta$，也把最高权增加同一向量；张量乘的是一维表示，权空间维数并不改变。这正是公式所显示的平移不变性。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

加格时只允许 $i=1,3$，所以
$$
L_{(2,2,0,0)}\otimes E
\cong L_{(3,2,0,0)}\oplus L_{(2,2,1,0)}.
$$
第二、第四坐标的前一坐标与它相等，加一后撞到平移权的墙。减格时只允许 $i=2,4$，所以
$$
L_{(2,2,0,0)}\otimes E^*
\cong L_{(2,1,0,0)}\oplus L_{(2,2,0,-1)}.
$$
第一、第三坐标和后一坐标相等，减一的项恰被删去。末尾变成负数不会被删去，因为这里允许所有弱递减的整权。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

$\rho=(1,0)$，$L_{(3,0)}$ 的权为 $(3,0),(2,1),(1,2),(0,3)$。加 $\lambda+\rho=(1,0)$ 后依次为 $(4,0),(3,1),(2,2),(1,3)$。前两项给 $L_{(3,0)},L_{(2,1)}$；第三项坐标相同，消失；最后一项排成 $(3,1)$ 需要单换位，故给 $L_{(2,1)}$ 一个负贡献。两份关于 $(2,1)$ 的贡献相消，只剩 $L_{(3,0)}$，与平凡表示张量的结果吻合。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

以 $E=L_{(1,0,0)}$ 为起点，加一格允许第一、第二坐标，得 $E\otimes E\cong L_{(2,0,0)}\oplus L_{(1,1,0)}$，分别为对称平方的六维和交替平方的三维。减一格允许第一、第三坐标，得 $E\otimes E^*\cong L_{(0,0,0)}\oplus L_{(1,0,-1)}$。这是标量的一维与无迹矩阵的八维，两个分解的总维数均为九。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

由加格式，$L_{(2,0,0)}\otimes E$ 有 $(3,0,0),(2,1,0)$ 两项。前者减格给 $(2,0,0),(3,0,-1)$，后者减格给 $(1,1,0),(2,0,0),(2,1,-1)$。由 $E\otimes E^*=1\oplus A$，需扣去一份 $(2,0,0)$，所以最终是四项
$$
L_{(2,0,0)}\oplus L_{(3,0,-1)}
\oplus L_{(1,1,0)}\oplus L_{(2,1,-1)}.
$$
对差权 $(a,b)=(\lambda_1-\lambda_2,\lambda_2-\lambda_3)$，A₂ 的 Weyl 维数是 $(a+1)(b+1)(a+b+2)/2$；四项依次为 $6,24,3,15$，合计 $48=6\cdot8$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

配对 $(w,v)\mapsto w\wedge v$ 将 $\bigwedge^2E$ 与 $E$ 非退化地配到 $\det E$，给所述等变同构。因此先对 $L_\lambda$ 用对偶逐格式减一个 $\varepsilon_i$，再整体加 $(1,1,1)$，正好是在其余两个不同坐标上各加一。允许的充要条件仍是结果为优势权（整体平移不改变这条比较条件）。对 $\lambda=(1,1,0)$，减格允许第二、第三坐标，分别得到 $(1,0,0)$ 和 $(1,1,-1)$；加上 $(1,1,1)$ 后，张量成分为 $L_{(2,1,1)}\oplus L_{(2,2,0)}$，维数分别为三和六。

</div>


## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

三个相邻差为 $2,0,3$。故 $\mathcal L_\lambda=(\det F_1^\vee)^2\otimes(\det F_3^\vee)^3\otimes\det V$。其中 $F_2$ 的 Plücker 因子指数为零，常值行列式因子来自 $\lambda_4=-1$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

两个权对应的最高权模分别是 $V$ 与 $\bigwedge^{n-1} V$，所以截面是 $V^\vee$ 与 $\bigwedge^{n-1}V^\vee$。第二个权同时加三时，$\mathcal L_\lambda$ 另张上常值线 $(\det V)^{-3}$，全局截面就扭转成 $\bigwedge^{n-1}V^\vee\otimes(\det V)^{-3}$；底层几何线丛没有变化。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

六个余切方向的权是所有 $\varepsilon_i-\varepsilon_j$，$i<j$，相加得 $(3,1,-1,-3)$。因此簇维数为六，且 $K_X=\mathcal L_{(-3,-1,1,3)}$。加上这组纤维字符对应的 $\kappa$，得支配权加正项 $\lambda+\kappa=(5,3,1,-1)$，三个 Plücker 指数均为二，所以所需的另一个因子确实丰沛。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

若有非零零次截面，完全可约性给一个不可约子模 $W$。标准旗标取值构造会给出 $W^\vee$ 中权为 $(1,0,1)$ 且被上三角幺幂群固定的非零向量。它必须是一个最高权向量，但第二坐标零小于第三坐标一，不是支配权，矛盾。此论证只排除零次截面，尚未判断更高次。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

给定权已经支配，故只有零次，截面最高权为 $(-\lambda_4,-\lambda_3,-\lambda_2,-\lambda_1)=(0,-1,-1,-3)$。可用原模的 $\lambda$ 计算维数，因为对偶不改维数。依次取对 $(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)$，因子为 $3,2,2,1,3/2,2$，积为 $36$。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

$t=(1,2,3,-1)$，可先换第一对，也可先换第二对：

$$
 \begin{aligned}
 (1,2,3,-1)&\to(2,1,3,-1)\to(2,3,1,-1)\to(3,2,1,-1),\\
 (1,2,3,-1)&\to(1,3,2,-1)\to(3,1,2,-1)\to(3,2,1,-1).
 \end{aligned}
$$

两条路径都做了三次严格倒序交换。终点减去 $\rho$ 得 $\mu=(0,0,0,-1)$，故唯一非零上同调在三次，其最高权为 $(1,0,0,0)$，是自然四维表示。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

三个起始相对次数为 $-3,1,1$。加 $\rho$ 得 $t=(1,3,1,-1)$，交换第一、第二项是合法负次反射，得到 $(3,1,1,-1)$。此时第二、第三项相等，对应第二个相对次数为 $-1$，直接像全零，所以新权上同调全零，也就推出原权全零。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

典范丛的指标是 $(-3,-1,1,3)$，加 $\rho$ 得 $(0,1,2,3)$。六对全倒序，排序得 $(3,2,1,0)$，减 $\rho$ 后为零。因此只在第六次有一维平凡表示。由 Serre 对偶，它与 $H^0(X,\mathcal O_X)$ 对偶，正是同一个平凡模；其它次数与 $\mathcal O_X$ 的正次对应，确为零。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

$t'=(4,3,1,-1)$，六个因子按字典序的指标对分别为 $1,3/2,5/3,2,2,2$，积为 $20$。因初始倒序次数一，Euler 特征是 $-20$。直接用 $t=(3,4,1,-1)$ 的六个因子得 $-1,1,4/3,3,5/2,2$，积同样为 $-20$。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

平移后的 $t$ 比原来的每项小二，重复关系和严格倒序全不变，所以消失与非零次数都不变。排序后的支配权也各减二；对应的对偶最高权各加二，即把原表示张上 $(\det V)^2$，维数不变。无排序 Euler 乘积只依赖各坐标之差，因而无法记住这个共同平移造成的中心字符变化。

</div>

## 第四十四章习题解答

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

令 $a=x_{12},b=x_{13},c=x_{23}$。式 (44.1) 给
$$
 da=dc=0,\qquad db=-a\wedge c.
$$
对于唯一三元组 $1<2<3$，两类不合格边模式分别为仅长边和仅两短边。因此在八个外单项式中，$b$ 与 $a\wedge c$ 的 Laplacian 特征值为一，其余六个特征值零。按次数排列，零特征基为
$$
 1;\qquad a,c;\qquad a\wedge b,b\wedge c;
 \qquad a\wedge b\wedge c.
$$
由调和代表与上同调类的对应，$H^0,H^1,H^2,H^3$ 的维数依次为 $1,2,2,1$，其余次数均为零。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

四个三元组为 $123,124,134,234$。$123$ 的短边 $12,23$ 都在而长边 $13$ 不在，故不合格。$124$ 只有短边 $12$ 在；$134$ 三条边全不在；$234$ 只有短边 $23$ 在，均合格。于是 $e(S)=1$。

直接计算 $x_S=x_{12}\wedge x_{23}$ 的微分为零，伴随微分只有三元组 $123$ 的项可起作用，得到
$$
 \delta x_S=-a_{13}b_{23}b_{12}(x_{12}\wedge x_{23})
            =-x_{13}.
$$
故 $d\delta x_S=d(-x_{13})=x_{12}\wedge x_{23}$、$\delta d x_S=0$，所以 $\mathcal Lx_S=x_S$，与对角公式相符。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

排序 $3,1,4,2$ 中，各元素的位置为 $w^{-1}(1)=2,w^{-1}(2)=4,w^{-1}(3)=1,w^{-1}(4)=3$。比较 $i<j$ 的位置，恰有
$$
 S_w=\{(1,3),(2,3),(2,4)\}.
$$
所以该基元属于三次上同调。又 $\rho=(3,2,1,0)$，其置换后为 $w\rho=(2,0,3,1)$，故权为 $(-1,-2,2,1)$。直接使用负根和也给
$$
 -(\epsilon_1-\epsilon_3)-(\epsilon_2-\epsilon_3)
 -(\epsilon_2-\epsilon_4)
 =-\epsilon_1-2\epsilon_2+2\epsilon_3+\epsilon_4.
$$
两种算法完全一致。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

按第 44.3 节记号，$P_1=a_Aa_Bb_D$，$P_4^*=a_Eb_Cb_B$。共享边 $B$ 在两个算子中分别对应 $a_B,b_B$。展开其中一个乘积：
$$
 \begin{aligned}
 P_4^*P_1
 &=a_Eb_Cb_Ba_Aa_Bb_D\\
 &=-a_Eb_Ca_A(I-a_Bb_B)b_D\\
 &=-a_Eb_Ca_Ab_D+a_Eb_Ca_Aa_Bb_Bb_D.
 \end{aligned}
$$
最后的六算子项与 $P_1P_4^*$ 抵消（通过不同指标的反交换关系，将其整理到同一顺序时有相反符号）。剩余项为
$$
 -a_Eb_Ca_Ab_D
 =a_Ea_Ab_Cb_D
 =a_Aa_Eb_Db_C.
$$
另一方面
$$
 P_2P_3^*=a_Aa_Eb_Fa_Fb_Cb_D
 =a_Aa_Eb_Cb_D-a_Aa_Ea_Fb_Fb_Cb_D.
$$
第二项与 $P_3^*P_2$ 的六算子项抵消，故 $\{P_2,P_3^*\}=a_Aa_Eb_Cb_D=-a_Aa_Eb_Db_C$。两个反交换子相加为零，这正是四顶点局部抵消的一组。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

由最大元素插入的递推，$n=4$ 时
$$
 \begin{aligned}
 P_4(t)&=(1+t)(1+t+t^2)(1+t+t^2+t^3)\\
 &=1+3t+5t^2+6t^3+5t^4+3t^5+t^6 .
 \end{aligned}
$$
所以零次至六次维数依次为 $1,3,5,6,5,3,1$，总维数 $P_4(1)=24$。一般地，将置换序列完全反向使每一个自然有序对是否成为倒序的性质交换，倒序数由 $k$ 变为 $\binom n2-k$。这给相应倒序集的双射，所以多项式系数以总次数的一半为中心对称。

</div>

## 第四十五章习题解答

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

记 $a=x_{12},b=x_{13},c=x_{23}$。微分满足 $db=-a\wedge c$，因此 $\alpha\gamma=[a\wedge c]=[-db]=0$。另一方面
$$
 \alpha\beta_2=[a\wedge b\wedge c]=\Omega,\qquad
 \gamma\beta_1=[c\wedge a\wedge b]=\Omega,
$$
因为第二个外积中 $c$ 越过其他两个外因子，产生两个负号相乘为正号。最高次类 $\Omega$ 为调和基元，确实非零。一次类仅为 $\alpha,\gamma$ 的线性组合，而 $\alpha^2=\gamma^2=\alpha\gamma=0$，所以它们生成的子代数没有任何正二次或更高次的非零元。实际 $H^2$ 有独立基元 $\beta_1,\beta_2$，故一次类不能生成全代数。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

$S$ 与 $T_1$ 不相交，并集为 $\{12,13,23\}$，对应线性序 $3,2,1,4$，且原外因子已经按序排列。故
$$
 u_S\smile u_{T_1}=[x_{12}\wedge x_{13}\wedge x_{23}]\ne0.
$$
$S$ 与 $T_2$ 也不相交，但并集 $U=\{12,13,34\}$ 只有不合格三元组 $134$，因它的两个短边在、长边不在。由 (44.4)，$\delta x_U=x_{12}\wedge x_{14}$，而 $e(U)=1$，故
$$
 x_{12}\wedge x_{13}\wedge x_{34}
 =d(x_{12}\wedge x_{14}).
$$
这就是第二个外积在相应一次更低的余链空间中的明确原像；它的上同调类因而为零。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

自然字典序的全部边为 $12,13,14,23,24,34$。故补集为 $S^c=\{12,14,34\}$，它对应 $S$ 的线性序完全反向，确为倒序集。连接 $S$ 与 $S^c$ 的按序列表得
$$
 13,23,24,12,14,34.
$$
其中跨两个列表的倒序有五对：$13>12$、$23>12,14$、$24>12,14$，所以外积符号为 $(-1)^5=-1$。于是 $u_Su_{S^c}=-\Omega$。两者次数都为三，交换顺序带来 $(-1)^{3\cdot3}=-1$，从而 $u_{S^c}u_S=+\Omega$。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

设 $y=\delta x_U/e(U)$，由 $dx_U=0$ 和 Laplacian 公式知 $dy=x_U$。对同一次数的任意闭余链 $z$，由伴随关系
$$
 \langle y,z\rangle=e(U)^{-1}\langle x_U,dz\rangle=0.
$$
因为每个边界都是闭余链，所以特别得到题设的边界正交性。又任意另一原像 $y'$ 满足 $d(y'-y)=0$，故 $y'=y+z$ 且 $z$ 是闭余链，和 $y$ 正交。于是
$$
 \|y'\|^2=\|y\|^2+\|z\|^2\ge\|y\|^2
$$
且等号仅当 $z=0$。所以 $y$ 是唯一的最小范数原像。所用性质实际上强于仅与边界正交：它和全部闭余链均正交。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

$n=5$ 时一次类 $v_i$ 的指标为 $1,2,3,4$。两个不同指标的乘积非零当且仅当不相邻，故按递增顺序的非零指标对为 $(1,3),(1,4),(2,4)$。这些乘积对应不同倒序基元，所以独立，二次维数为三（也等于 $\binom{5-2}{2}$）。整个上同调的 Poincaré 多项式为
$$
 (1+t)(1+t+t^2)(1+t+t^2+t^3)(1+t+t^2+t^3+t^4).
$$
二次项可以来自任意两个不同因子的一次项（共有 $\binom42=6$ 种），或来自后三个因子的一个二次项（共三种）。因此整个 $H^2$ 维数为九，比一次类生成的二次部分多六个独立方向。

</div>

## 第四十六章习题解答

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

两个翻转边分别贡献 $-\epsilon_1+\epsilon_4$ 与 $-\epsilon_2+\epsilon_3$，故 $\lambda(S)=(-1,-1,1,1)$。从 $\rho=(3,2,1,0)$ 计算出度，得到 $(2,1,2,1)$。平方差给
$$
 e(S)=\frac{14-(4+1+4+1)}2=2.
$$
三元组 $124$、$134$ 都只有长边 $14$ 被翻转，两条短边未翻转，各贡献一。不合格的三元组只有这两个：$123$、$234$ 均只有短边 $23$ 被翻转，满足两条传递要求。因此直接三元组计数也为二。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

由 (46.7) 以及 $D_n=\operatorname{lcm}(1,\ldots,E_n)$，
$$
 \begin{array}{c|c|c|c}
 n&E_n&D_n&\text{未排除的挠素数}\\\hline
 4&2&2&2\\
 5&5&60&2,3,5\\
 6&8&840&2,3,5,7\\
 7&14&360360&2,3,5,7,11,13
 \end{array}
$$
例如 $E_7=7(49-1)/24=14$，$D_7=2^3\cdot3^2\cdot5\cdot7\cdot11\cdot13=360360$。该充分条件排除表中最后一列之外的所有素数；留在最后一列中的素数不一定都会产生挠。每个 $D_n$ 是整个整数上同调挠子群的一个湮灭元。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

正能量整数复形的全部上同调被 $e$ 消去。假如 $u$ 同时被 $p^r$ 消去，其中 $r\ge1$，由于 $\gcd(p^r,e)=1$，存在整数 $a,b$ 满足 $ae+bp^r=1$。于是
$$
 u=aeu+bp^r u=0,
$$
故不可能出现非零 $p$ 幂阶上同调元素。将复形改系数为 $\mathbb F_p$ 后，$e$ 的剩余类非零且可逆。由 (46.3)，算子 $h=e^{-1}\delta$ 满足 $dh+hd=I$，所以该权子复形有一个全次数的链收缩，整个复形正合。这比仅判断整数挠的阶更强，因为它直接证明了换系数后的正合性。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

在 $2r+1$ 个顶点的循环竞赛图中，每顶点有 $r$ 条出边和 $r$ 条入边。删除一个顶点 $v$ 后，原先指向 $v$ 的 $r$ 个顶点各损失一条出边，故出度变为 $r-1$；原先被 $v$ 指向的另 $r$ 个顶点只损失一条入边，出度仍为 $r$。因此
$$
 \sum_{i=1}^{2r}\binom{d_i}{2}
 =r\binom r2+r\binom{r-1}{2}=r(r-1)^2.
$$
三循环计数给
$$
 e=\binom{2r}{3}-r(r-1)^2
 =\frac{r(r^2-1)}3=\frac{n(n^2-4)}{24}.
$$
因为这种出度分布已使固定总出度下的二项式和达到最小值，所以所得确为所有 $n$ 元竞赛图的最大三循环数。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

三元时最大能量为 $E_3=3(9-1)/24=1$。因此能量只有零或一。在正能量部分上 (46.3) 给 $d\delta+\delta d=I$，此式在整数上已经是链收缩，故该部分整数上同调为零。零能量部分的微分为零，倒序集基按次数给
$$
 (1+t)(1+t+t^2)=1+2t+2t^2+t^3.
$$
故整数上同调各次自由秩为 $1,2,2,1$，不含挠。整个推理只用能量一为单位以及整数算子恒等式；改到任何交换含幺环时，一仍是单位，链收缩仍成立，零能量基仍是自由基且微分为零，因此相同自由秩与倒序基结论保留。

</div>

## 第四十七章习题解答

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

从 (47.1) 用分次 Leibniz 规则，
$$
 \begin{aligned}
 \partial(bc)&=(-ad)c-b(-ae-bf)=acd-abe,\\
 \partial(acd)&=-a(-ae-bf)d=-abdf,\\
 \partial(abe)&=-a(-ad)e+ab(-df)=-abdf.
 \end{aligned}
$$
所以从 $bc$ 到 $(acd,abe)$ 的列向量为 $(1,-1)^{\mathsf T}$，从后者到 $abdf$ 的行向量为 $(-1,-1)$。第一箭头单射，第二箭头满射，第二箭头的核为所有 $(r,-r)$，恰为第一箭头的像。因此该权复形在整数上每一处均正合。相同证明也适用于任意交换含幺系数环。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

对
$$
 M_1=\begin{pmatrix}1&-1\\1&1\end{pmatrix},
$$
先做第二行减第一行，得 $\left(\begin{smallmatrix}1&-1\\0&2\end{smallmatrix}\right)$，再做第二列加第一列，得 $\operatorname{diag}(1,2)$。两个操作均可逆且整数，所以余核恰为一个 $\mathbb Z/2\mathbb Z$ 循环群。在原目标基 $(ade,bdf)$ 中，像生成元分别为 $ade+bdf$ 与 $-ade+bdf$。这说明 $[bdf]=[ade]$ 且 $2[ade]=0$；若 $ade$ 本身在像中，则须有整数 $s,t$ 使 $(s-t,s+t)=(1,0)$，两式相加得 $2s=1$，不可能。因此 $[ade]$ 为非零二挠类。两生成元取差给
$$
 \partial(cd-be)=2ade,
$$
这就是所需明确整数原像。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

由 (47.4)，
$$
 \partial(ace+bcf)=(-acdf-abef)+(acdf-abef)=-2abef.
$$
故它模二闭。表 47.1 表明其权 $(-2,0,0,2)$ 只在三次和四次出现，二次不存在该权的余链；因为微分严格保持整数权的子复形分解，模二后这条分解也仍保持，所以 $ace+bcf$ 不能为边界，给出非零三次类。

对于改系数短正合列 $0\to C\xrightarrow{\times2}C\to C\otimes\mathbb F_2\to0$，连接映射可由将模二闭余链提升为整数余链并将其整数微分除以二来计算。这里提升取 $ace+bcf$，微分除二恰为 $-abef$，从而连接到 $[-abef]$。第五行的整数余核关系给 $[acdf]=[abef]$ 且阶为二，因此此连接类是整数四次的非零二挠类。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

由整数答案，各次自由秩为
$$
 (1,3,5,6,5,3,1),
$$
且整数挠恰在三、四次均有一个二挠生成元。对 $p=2$，(47.7) 的左项在三、四次各增加一维，右项在二、三次各增加一维，故模二维数为 $(1,3,6,8,6,3,1)$。对 $p=3$，二挠群的模三商和三挠子群均为零，因此模三维数为自由秩序列 $(1,3,5,6,5,3,1)$。其交替和分别为
$$
 1-3+6-8+6-3+1=0,\qquad
 1-3+5-6+5-3+1=0.
$$
一个整数 $p$ 挠生成元在 (47.7) 中同时贡献其本次数与前一次数的一维模 $p$ 上同调，两次数相邻，交替和中正负抵消。所以 Euler 特征不能检出这类挠信息。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

在模二外代数中交换符号全部为一，但每个外因子的平方仍严格为零（外代数的交替关系在特征二也要求这一点）。故
$$
 (cd+be)abef=cdabef+beabef=abcdef+0=abcdef.
$$
其类非零，因为全边集为倒序集，零能量子复形的全部微分为零。同一二次类与 $ace+bcf$ 的乘积展开为
$$
 cdace+cdbcf+beace+bebcf.
$$
第一、第二项各含重复因子 $c$；第三项含重复因子 $e$；第四项含重复因子 $b$。故四项均在余链层为零，整个杯积为零。这次不需要另外找出使非零外积变成边界的原像。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**练习 48.1 的解答。** 例题 48.6 给出 $\rho=2\epsilon_1+\epsilon_2$，权空间的 Killing 对偶配对是标准内积的 $1/12$。若 $\lambda=x_1\epsilon_1+x_2\epsilon_2$，则命题 48.4 的公式变为
$$
c_\lambda=\frac{x_1(x_1+4)+x_2(x_2+2)}{12}.
$$
依次代入 $\omega_1=\epsilon_1$、$\omega_2=\epsilon_1+\epsilon_2$ 和 $2\omega_1=2\epsilon_1$，得 $5/12,\,8/12,\,1$。伴随模的权为各个根和零。根 $2\epsilon_1=2\alpha_1+\alpha_2$ 在全部权中最高，因为其与任一正根以及零的差都在 $Q_+$ 内，负根更低。因此正根算子杀死 $\mathfrak g_{2\epsilon_1}$ 中的向量，伴随模的最高权为 $2\omega_1$。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**练习 48.2 的解答。** 在第一条简单根的秩一三元组中，$e_1v=0$，$h_1v=-2v$。对 $k\ge1$，秩一公式给
$$
e_1 f_1^k v=-k(k+1)f_1^{k-1}v.
$$
若 $f_1^kv$ 首次为零，等式右边的系数非零且 $f_1^{k-1}v\ne0$，矛盾。故所有降根向量非零。由 $[h_1,f_1]=-2f_1$，其 $h_1$ 特征值是 $-2-2k$，彼此不同，因而给出无穷个线性无关向量。这个论证只在第一条简单根的 $\mathfrak{sl}_2$ 中进行，每一步所用的最高权标签都是 $\lambda(h_1)=-2$，第二条简单根的标签并不进入这些等式。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**练习 48.3 的解答。** 写 $v_1,v_2$ 为两侧的最高向量，令 $V=L_{\mathfrak g_1}(\lambda_1)\otimes L_{\mathfrak g_2}(\lambda_2)$。各李代数分量作用于独立槽，因而给出直和李代数的表示。$v_1\otimes v_2$ 为权 $(\lambda_1,\lambda_2)$ 的最高向量，且该权空间就是 $\mathbb C v_1\otimes\mathbb C v_2$。任一张量 $(u_1v_1)\otimes(u_2v_2)$ 均可通过两个包络代数分别作用于此向量得到，而这些张量张成全空间，故最高向量生成 $V$。由定理 48.5 拆成简单模后，每个因子都须收到生成向量的非零投影。各投影均在同一最高权空间中，所以由该空间一维知只有一个因子。于是 $V\simeq L(\lambda_1,\lambda_2)$。

在两个 $\mathfrak{sl}_2$ 因子的情形，秩一权集分别是 $\{2,0,-2\}$ 与 $\{1,-1\}$，各权重数一。六个有序对 $(2,1),(2,-1),(0,1),(0,-1),(-2,1),(-2,-1)$ 因而各出现一次。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**练习 48.4 的解答。** 由命题 48.2，有限维模的 Weyl 轨道重数恒定，故 $w_0\lambda$ 出现且重数一。$L(\lambda)$ 的所有权在 $\lambda-Q_+$ 中；用 $w_0$ 作变换，它们也在 $w_0\lambda+Q_+$ 中。对偶作用规定 $(X\varphi)(v)=-\varphi(Xv)$，所以对偶权为原权的相反数，重数相同。因此对偶模的权都不超过 $-w_0\lambda$，该权空间一维且被正根向量杀死。对偶模仍简单，因为它的任一非零真子模的零化子会是原模的非零真子模。于是定理 48.3 给出 $L(\lambda)^*\simeq L(-w_0\lambda)$。

对于 $C_2$，反射根 $2\epsilon_1$ 与 $2\epsilon_2$ 分别翻转两个坐标，两者复合为 $-I$，把全部正根送到负根，故可取 $w_0=-I$。于是 $-w_0\lambda=\lambda$，每个简单模都与其对偶同构。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**练习 48.5 的解答。** $\Omega$ 中心，所以 $K=\ker\Omega^N$ 是子模。取 $K$ 的有限组成列。$\Omega^N$ 在各个简单商上为零，故这些商的 Casimir 标量均为零，命题 48.4 与 $L(0)\simeq\mathbb C$ 表明每个商都平凡。因为 $\mathfrak g$ 完满，引理 6.3 使整个 $K$ 上的作用为零，故 $K\subseteq M^{\mathfrak g}$。反过来，若 $v\in M^{\mathfrak g}$，每项 $b_a b^a v$ 都为零，因为 $b^a\in\mathfrak g$，故 $\Omega v=0$ 且 $v\in K$。因此对每个 $N\ge1$ 都有 $\ker\Omega^N=M^{\mathfrak g}$，整个证明只用了简单组成因子。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**练习 49.1 的解答。** 唯一正根是 $2\omega$，故 $\rho=\omega$，非平凡反射把 $\omega$ 变成 $-\omega$。由定理 49.3，
$$
\chi_{n\omega}=\frac{x^{n+1}-x^{-n-1}}{x-x^{-1}}
             =\sum_{j=0}^n x^{n-2j}.
$$
末式乘 $x-x^{-1}$ 后中间项两两消去，所以给出权 $(n-2j)\omega$，$0\le j\le n$，每个一次，维数 $n+1$。

若 $\mu=-(n+2)\omega$，则 $\mu+\rho=-(n+1)\omega$，与 $\lambda+\rho$ 等长，左边为零。右边的非零重数项恰来自 $1\le k\le n+1$，它们的权 $\mu+k(2\omega)$ 从 $-n\omega$ 依次走到 $n\omega$，重数均为一。内积系数之和是 $2\|\omega\|^2\sum_{k=1}^{n+1}(-n-2+2k)=0$，故右边也为零。这个等式在该权只给出 $0=0$，而显式特征标给 $m(\mu)=0$。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**练习 49.2 的解答。** $\lambda+\rho=(a+b+2)\epsilon_1+(b+1)\epsilon_2$。依次对 $\epsilon_1-\epsilon_2,2\epsilon_2,\epsilon_1+\epsilon_2,2\epsilon_1$ 计算 $(\lambda+\rho,\alpha)/(\rho,\alpha)$，得到
$$
a+1,\qquad b+1,\qquad (a+2b+3)/3,\qquad (a+b+2)/2 .
$$
因此维数为 $(a+1)(b+1)(a+2b+3)(a+b+2)/6$。依次代入 $(a,b)=(1,0),(0,1),(2,0),(0,2)$，得到 $4,5,10,14$。自然模维数是 $4$。其二次外幂维数是 $6$，原始部分是到一维标量空间的满射缩并的核，故维数 $5$。伴随模由八个一维根空间与二维 Cartan 子代数组成，故维数 $10$。三者的最高权分别是 $\omega_1,\omega_2,2\omega_1$。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**练习 49.3 的解答。** 取 $\mu=0$。按例题 48.6 的 Killing 对偶归一化，短根平方长为 $2/12=1/6$，长根为 $4/12=1/3$。取 $\lambda=2\epsilon_1$、$\rho=2\epsilon_1+\epsilon_2$，得 $c_\lambda=(\lambda,\lambda+2\rho)=12/12=1$。因此左边为 $m(0)$。对每个正根 $\alpha$，只有 $k=1$ 的 $m(k\alpha)$ 非零，因为根系约化且伴随模的非零权恰为根。它们的重数都是一，故右边为
$$
2\sum_{\alpha\in R^+}(\alpha,\alpha)=2(2/6+2/3)=2 .
$$
所得 $m(0)=2$，与二维 Cartan 子代数正是零权空间相符。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**练习 49.4 的解答。** $C_2$ 的 Weyl 群由独立翻转坐标与交换坐标生成，正好是八个有符号置换。取 $\eta=\omega_2+\rho=3\epsilon_1+2\epsilon_2$。权 $x\epsilon_1+y\epsilon_2$ 的简单根坐标是 $(x,(x+y)/2)$。若 $w\eta$ 的第一坐标为负，则 $w\eta-\rho$ 的第一简单根坐标为负。若第一坐标为正而第二坐标为负，则 $w\eta$ 为 $(3,-2)$ 或 $(2,-3)$，减去 $\rho$ 后第二简单根坐标分别为 $-1$、$-2$，故均无正根分拆。

余下两个元素是恒等变换及交换 $s_1$。恒等变换给 $w\eta-\rho=\epsilon_1+\epsilon_2=\alpha_1+\alpha_2$，有一项取正根 $\epsilon_1+\epsilon_2$ 的分拆，以及一项各取 $\alpha_1,\alpha_2$ 的分拆。交换给 $w\eta-\rho=2\epsilon_2=\alpha_2$，只有单取 $\alpha_2$ 的一种分拆，且 $\varepsilon(s_1)=-1$。因此零权重数为 $2-1=1$。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**练习 49.5 的解答。** 张量积的权为两边的权相加，所以其特征标为乘积。乘上 $D$，按定理 49.3 得 $A_{\lambda+\rho}\operatorname{ch}M$。对每个 $w$，用 $\operatorname{ch}M=\sum_\nu m_M(\nu)e^{w\nu}$，因为它在 $W$ 下不变。展开 $A_{\lambda+\rho}$ 并交换两个有限求和，得到右边所述的 $\sum_\nu m_M(\nu)A_{\lambda+\rho+\nu}$。

当 $\lambda=\omega_2$，$\lambda+\rho$ 的坐标为 $(3,2)$。自然模的四个权是 $\epsilon_1,-\epsilon_1,\epsilon_2,-\epsilon_2$，各出现一次。相应平移后的权为 $(4,2),(2,2),(3,3),(3,1)$。中间两个由交换坐标的反射固定，所以其交错和为零。首尾两个是正则支配权，减去 $\rho=(2,1)$ 得到 $\omega_1+\omega_2,\omega_1$。因此约去非零的 $D$ 后，张量积的特征标恰为这两个简单模的特征标之和。简单特征标线性无关，因为在有限个不同最高权中取一个极大者，其首项系数不会被其他项抵消。用第四十八章的完全可约性，得到
$$
L(\omega_2)\otimes L(\omega_1)\simeq
L(\omega_1+\omega_2)\oplus L(\omega_1).
$$
两因子的重数均为一，维数核对为 $5\cdot4=16+4$。

</div>
