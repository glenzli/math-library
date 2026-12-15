# 第十章　三角、截断与上同调

对 $0\to\mathbb Z\xrightarrow{\times m}\mathbb Z\to\mathbb Z/m\to0$，前两个对象之间的映射锥已是 $\mathbb Z/m$ 的自由模型。将这个模型的次数 $-1$ 投影到源的移位，可得到 $\mathbb Z/m\to\mathbb Z[1]$ 的导出态射。这条箭头把短正合列延长为一个三角。截断任意复形时，同样可以用三角表达去掉某些次数以后留下的上同调。

## 10.1 锥三角与旋转的符号

在上链记号中，$C(f)^n=Y^n\oplus X^{n+1}$，微分为 $(y,x)\mapsto(d_Yy+f x,-d_Xx)$。记 $i:Y\to C(f)$ 为包含，$\pi:C(f)\to X[1]$ 为投影。本章采用锥三角

$$
X\xrightarrow f Y\xrightarrow i C(f)\xrightarrow{-\pi}X[1].
$$

选择负投影后，第三章短正合列的连接态射与三角中的箭头有同样的符号。

**外部输入定理 10.1（同伦与导出范畴的三角结构）**　对加性范畴，复形同伦范畴以移位为平移、以同构于上述锥三角的三角为特异三角，构成三角范畴。对阿贝尔范畴，关于拟同构的局部化仍为三角范畴，特异三角是这些三角的像及与其同构的三角。这个输入提供一般三角公理，下面在锥模型中直接计算旋转、同调正合性以及截断。 [Stacks Project，Distinguished triangles in the homotopy category，Definition 13.10.1 与 Proposition 13.10.3](https://stacks.math.columbia.edu/tag/014P) · [Derived categories，Lemma 13.11.2 与 Definition 13.11.3](https://stacks.math.columbia.edu/tag/05RR)

**命题 10.2**　锥三角向前旋转所得

$$
Y\xrightarrow i C(f)\xrightarrow{-\pi}X[1]\xrightarrow{-f[1]}Y[1]
$$

在同伦范畴中同构于 $i$ 的锥三角。

**证明**　$C(i)^n=Y^n\oplus X^{n+1}\oplus Y^{n+1}$，写元素为 $(y,x,v)$，微分为 $(d_Yy+f x+v,-d_Xx,-d_Yv)$。定义 $r:C(i)\to X[1]$ 送 $(y,x,v)$ 到 $-x$。截面 $s(x)=(0,-x,f x)$ 是链映射。核是由第一和第三分量构成的 $C(1_Y)$，它可缩。由于 $r$ 有截面，$C(i)$ 作为复形分解为此核与 $X[1]$，故 $r,s$ 互为同伦逆。$r$ 与 $C(f)\to C(i)$ 的复合给出 $-\pi$。而 $i$ 的锥三角末箭头取第三分量的负值，与 $s$ 复合为 $-f[1]$。这给出所需的三角同构。证毕。

## 10.2 按代表元读长正合列

锥的逐次短正合列 $0\to Y\to C(f)\to X[1]\to0$ 的连接态射，在移位识别后由 $f$ 诱导。将投影换为负投影后，正合性仍成立，因为负号不改变像与核。由第三章定理 3.2，锥三角给出

$$
\cdots\to H^n(X)\to H^n(Y)\to H^n(C(f))
\to H^{n+1}(X)\to\cdots.
$$

同调保拟同构，故此结论对导出范畴中的每条特异三角成立。

现在取逐次短正合列 $0\to A\xrightarrow j B\xrightarrow q C\to0$。由第三章命题 3.4，$C(j)\to C$ 是拟同构，故导出范畴中的第三箭头是屋顶

$$
C\longleftarrow C(j)\xrightarrow{-\pi}A[1].
$$

对次数 $n$ 的循环 $c$，取 $b$ 提升 $c$，写 $d_B b=j a$。$(b,-a)$ 是 $C(j)^n$ 的循环，投到 $c$。对它取负投影得到 $a$，所以导出三角的同调连接箭头就是第三章的 $[c]\mapsto[a]$。一般阿贝尔范畴中可沿满态射换基作同样计算，所得等式可消去换基使用的满态射。

当 $j$ 为整数上的乘 $m$ 时，自由模型 $C(j)$ 在次数 $-1,0$ 的箭头乘 $m$。到 $\mathbb Z[1]$ 的箭头在次数 $-1$ 为乘 $-1$。按第九章用这份自由模型的坐标计算，它在 $\operatorname{Ext}^1_{\mathbb Z}(\mathbb Z/m,\mathbb Z)$ 中是 $[-1]_m$。这个符号来自锥的箭头次序与所选负投影。

这个比较也可以逐次写出。对模的短正合列 $0\to B'\xrightarrow{j}B\to B''\to0$，固定 $A$ 的投射分解 $P$。取 $\operatorname{Ext}^n_R(A,B'')$ 的循环 $\alpha:P_n\to B''$，提升为 $b:P_n\to B$，并写 $bd_{n+1}=ju$。第六章的 Hom 微分取预复合，故其连接像是 $[u]$。另一方面，$\alpha$ 对应于 $P\to B''[n]$ 的链映射。经 $C(j)[n]\to B''[n]$ 提升时，可在次数 $-n$ 取 $b$，在次数 $-n-1$ 取 $(-1)^n u$。这是链映射，因为 $C(j)[n]$ 的这支微分是 $(-1)^n j$，而 $u d_{n+2}=0$ 由消去 $j$ 得出。再与负投影复合，所得映射由 $(-1)^{n+1}u$ 代表。这样，第九章逐次直接读出的 $\operatorname{Ext}^n\cong\operatorname{Hom}_D(A,B''[n])$ 同构，与三角的连接映射之间相差因子 $(-1)^{n+1}$。如需让固定第一变量的两组连接箭头逐次一致，可在第 $n$ 次比较上统一乘 $(-1)^{n(n+1)/2}$，因为相邻两次的乘数之比正好是 $(-1)^{n+1}$。

**命题 10.3**　若 $X\xrightarrow fY\xrightarrow gZ\xrightarrow kX[1]$ 为特异三角，固定 $W$ 后，沿此三角及其移位取 $\operatorname{Hom}(W,-)$ 或 $\operatorname{Hom}(-,W)$ 都得到长正合列。

**证明**　先核对相邻两个箭头复合为零。锥三角中 $(-\pi)i=0$，而 $if$ 的零同伦把 $x$ 送到 $(0,x)$，因为

$$
d_{C(f)}(0,x)+(0,d_Xx)=(f x,-d_Xx)+(0,d_Xx)=(fx,0).
$$

对旋转后的锥三角也应用这两个等式，便得到所有相邻复合为零。

设 $u:Y\to W$ 满足 $uf=0$。把 $X\to Y$ 送到零与恒等构成的三角 $0\to W\xrightarrow{1}W\to0$ 的头两项。第一个方块由 $uf=0$ 交换。三角态射公理给出 $Z\to W$，中间方块说明 $u$ 经过 $g$，这就是 $\operatorname{Hom}(-,W)$ 的正合性。对另一方向，设 $v:W\to Y$ 满足 $gv=0$。用 $v$ 与零箭头将 $W\to0$ 送到旋转后的 $Y\to Z$，并取源三角 $W\to0\to W[1]\xrightarrow{-1}W[1]$。补出的 $a:W[1]\to X[1]$ 满足 $(-f[1])a=-v[1]$，故 $v=f\,a[-1]$。旋转和移位把这两个因子判据带到长列的每一项。证毕。

## 10.3 两种保留上同调的截断

对整数 $r$，定义 $\tau_{\le r}X$ 在次数 $n<r$ 等于 $X^n$，在 $n=r$ 用 $\ker d_X^r$，其后为零。$\tau_{\ge r}X$ 在次数 $n>r$ 等于 $X^n$，在 $n=r$ 用 $\operatorname{coker}d_X^{r-1}$，其前为零。微分由核的分解或余核的下降得到，并且有自然链映射

$$
\tau_{\le r}X\longrightarrow X,\qquad X\longrightarrow\tau_{\ge r}X.
$$

在次数 $r$，前者保留全部循环和原来的边界，后者先将边界除去，再取在诱导微分下的循环。两者在保留侧的次数均诱导上同调同构，在另一侧次数给出零。这些截断保拟同构。它们也保持链同伦。对上截断，在顶端只需把 $h^r$ 限制到循环，此时 $h^{r+1}d^r$ 为零。对下截断，在最底端将同伦等式模掉边界，并将 $h^{r+1}$ 投到次数 $r$ 的余核。

**命题 10.4（截断三角）**　在导出范畴中存在特异三角

$$
\tau_{\le r}X\longrightarrow X\longrightarrow\tau_{\ge r+1}X
\longrightarrow(\tau_{\le r}X)[1].
$$

**证明**　取 $\tau_{\le r}X\to X$ 的逐次商复形 $Q$。它在第 $r$ 次为 $X^r/\ker d^r\cong\operatorname{im}d^r$，在 $r$ 以上同于 $X$，在 $r$ 以下为零。它自然满射到 $\tau_{\ge r+1}X$。核只有次数 $r,r+1$ 非零，微分识别为 $\operatorname{im}d^r$ 的恒等。故该核可缩，$Q$ 到下截断为拟同构。把第 10.2 节的短正合列三角用于 $\tau_{\le r}X\to X\to Q$，即得所求。证毕。

截断之间的连接箭头可以非零。令 $R=k[\epsilon]/(\epsilon^2)$，取 $X=[R\xrightarrow{\epsilon}R]$，次数为 $-1,0$。低次上同调为 $\epsilon R\cong k$，高次上同调为 $k=R/\epsilon R$，所以三角为 $k[1]\to X\xrightarrow{q}k\to k[2]$。若末箭头为零，命题 10.3 对 $\operatorname{Hom}_D(k,-)$ 的正合性将给出 $q$ 的右逆。取第六章的周期自由分解 $P\to k$，由第九章可用链映射 $P\to X$ 代表这个右逆。次数 $0,-1$ 分别设为乘 $a,b$。合成 $q$ 给出恒等，要求 $a\equiv1\bmod\epsilon$。次数 $-1,-2$ 的链条件分别要求 $\epsilon b=a\epsilon$、$b\epsilon=0$，两式迫使 $a\epsilon=0$，与 $a\equiv1\bmod\epsilon$ 矛盾。因此这个连接箭头在 $\operatorname{Ext}^2_R(k,k)\cong k$ 中非零，它记录了两次上同调之间的数据。

## 10.4 标准 t-结构与心

记 $D^{\le r}$ 为仅在 $n\le r$ 可能有上同调的对象所成的满子范畴，$D^{\ge r}$ 同理。标准 t-结构由 $D^{\le0}$ 与 $D^{\ge0}$ 组成。它的三个条件是移位封闭关系 $D^{\le0}[1]\subseteq D^{\le0}$、$D^{\ge0}[-1]\subseteq D^{\ge0}$，正交关系 $\operatorname{Hom}_D(D^{\le0},D^{\ge1})=0$，以及命题 10.4 在 $r=0$ 给出的截断三角。

移位条件由次数定义得到。为证正交，先将 $X\in D^{\le0}$ 换为 $\tau_{\le0}X$，将 $Y\in D^{\ge1}$ 换为 $\tau_{\ge1}Y$，再取屋顶 $\tau_{\le0}X\leftarrow W\to\tau_{\ge1}Y$。左箭头是拟同构，所以 $H^n(W)=0$ 对 $n>0$。依第九章的有界屋顶构造，可将中间替换为 $\tau_{\le0}W$。从它到 $\tau_{\ge1}Y$ 的链映射只能逐次为零，因为非零次数不相交。故原屋顶表示零态射。平移指标后也得到 $\operatorname{Hom}_D(D^{\le r},D^{\ge r+1})=0$。

截断还有相应的伴随性质。对 $U\in D^{\le r}$，向命题 10.4 的三角施加 $\operatorname{Hom}(U,-)$。与

$$
\operatorname{Hom}(U,\tau_{\le r}X)\longrightarrow\operatorname{Hom}(U,X)
$$

相邻的两端分别是 $\operatorname{Hom}(U,(\tau_{\ge r+1}X)[-1])$ 与 $\operatorname{Hom}(U,\tau_{\ge r+1}X)$，都因正交性为零，故中间箭头为同构。这说明 $\tau_{\le r}$ 是包含 $D^{\le r}\hookrightarrow D$ 的右伴随。对 $V\in D^{\ge r}$，向 $r-1$ 处的截断三角施加 $\operatorname{Hom}(-,V)$，两端由 $\tau_{\le r-1}X$ 及其上移给出，均因正交性为零。因此 $\operatorname{Hom}(\tau_{\ge r}X,V)\to\operatorname{Hom}(X,V)$ 为同构，$\tau_{\ge r}$ 是左伴随。

$D^{\le0}\cap D^{\ge0}$ 称为心。对其中的 $X$，先作 $\tau_{\le0}$ 再作 $\tau_{\ge0}$，得到次数零的对象 $H^0(X)$，且两条比较箭头均为拟同构。若两个心对象已写成 $M[0],N[0]$，将屋顶中间对象截断在次数零以下。两条出箭头在次数零都消去边界，所以均经过 $H^0(W)[0]$，且左箭头在 $H^0$ 上为同构。原屋顶因此给出唯一的底层态射 $H^0(f)H^0(s)^{-1}:M\to N$。反过来每个这样的态射给出一个集中在次数零的链映射。于是心通过 $H^0$ 等价于原阿贝尔范畴。

## 练习

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ha-triangle-1">

**练习 10.1**　求零映射 $f:X\to Y$ 的锥与三角的第二、第三箭头，再把三角旋转一次。

</div>

<div data-mb-exercise="ha-triangle-2">

**练习 10.2**　令 $X$ 在次数 $-1,0$ 各为 $\mathbb Z/4$，微分乘二。写出 $\tau_{\le-1}X$、$\tau_{\ge0}X$ 及各自的上同调，说明截断三角保留了哪个次数的信息。

</div>

<div data-mb-exercise="ha-triangle-3">

**练习 10.3**　用第 10.4 节的正交关系证明 $\operatorname{Hom}_D(M[0],N[-1])=0$，其中 $M,N$ 为模。再用有界上方投射分解直接检查这个等式。

</div>
