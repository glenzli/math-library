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
