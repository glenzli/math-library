# 第二十四章　绕底圆越来越多次，挠同调的大小怎样增长

第五章的环面丛公式把一个三维流形的一次整系数同调写成二阶整数矩阵的余核。若沿底圆取越来越高次数的循环覆盖，这些矩阵就换成同一个单值变换的高次幂减单位阵。我们想知道的是，这些覆盖留下的有限挠子群究竟会指数增长、只按次数线性增长，还是反复回到同样几种大小。这里必须同时记住矩阵秩：行列式为零不等于挠子群的阶为零，而且自由生成元的出现与有限挠类的变化是两件不同的事。

## 24.1 循环覆盖与 Smith 数

设 $A\in SL_2(\mathbb Z)$，$T_A$ 为第五章定义的映射环面。沿底圆取 $m$ 层覆盖，所得流形为 $T_{A^m}$，$m\ge1$。第五章的（5.7）给出
$$
H_1(T_{A^m};\mathbb Z)=\mathbb Z\oplus G_m,\qquad
G_m=\mathbb Z^2/(A^m-I)\mathbb Z^2,
\tag{24.1}
$$
其中第一个自由因子来自底圆。记 $b_m$ 为这个一次同调的秩，$\tau_m=|\operatorname{Tor}H_1(T_{A^m};\mathbb Z)|$ 为挠子群的阶。平凡群的阶为一。两种记号分别记录自由维数和有限阶元素的总数。

令 $B_m=A^m-I$。对其二阶整数 Smith 标准形，若 $\operatorname{rank}B_m=2$，记 $d_m$ 为四个元素的正最大公因数，则
$$
G_m\simeq\mathbb Z/d_m\oplus\mathbb Z/(|\det B_m|/d_m),
\qquad b_m=1,\quad \tau_m=|\det B_m|.
\tag{24.2}
$$
若秩为一，则 $G_m\simeq\mathbb Z\oplus\mathbb Z/d_m$，故 $b_m=2,\tau_m=d_m$。若矩阵全零，则 $G_m=\mathbb Z^2$，故 $b_m=3,\tau_m=1$。这些结论由 Smith 对角化的整数可逆变换得到；秩降后不能再用行列式的绝对值计算挠子群的大小。

设 $a=\operatorname{tr}A$，$u_m=\operatorname{tr}(A^m)$。由 Cayley–Hamilton 等式 $A^2-aA+I=0$，对 $m\ge1$ 左乘 $A^{m-1}$ 再取迹，得到整数递推
$$
u_0=2,\quad u_1=a,\quad u_{m+1}=au_m-u_{m-1}.
\tag{24.3}
$$
因为 $\det A^m=1$，二阶行列式直接展开给
$$
\det B_m=2-u_m.
\tag{24.4}
$$
所以在满秩情况下，所有覆盖的挠子群阶只由初始迹及递推确定；但其 Smith 因子仍要用矩阵的具体元素计算。

## 24.2 双曲型：指数增长与准确的常数

**定理 24.1（双曲环面丛的挠增长）。** 若 $|a|>2$，令 $\lambda$ 为 $A$ 的绝对值大于一的实特征值，则对所有 $m\ge1$，$b_m=1$，且
$$
\tau_m=|\lambda|^m |1-\lambda^{-m}|^2 .
\tag{24.5}
$$
特别地，
$$
\lim_{m\to\infty}\frac{\log\tau_m}{m}=\log|\lambda|,
\qquad
\lim_{m\to\infty}\frac{\tau_m}{|\lambda|^m}=1.
\tag{24.6}
$$

**证明。** 二阶特征方程为 $t^2-at+1=0$，判别式 $a^2-4>0$。其两根实且互为倒数，其中一根 $\lambda$ 满足 $|\lambda|>1$。故 $A$ 在实数上可对角化，$A^m-I$ 的两个特征值为 $\lambda^m-1$ 与 $\lambda^{-m}-1$，均非零。所以（24.2）适用。两者乘积按
$$
(\lambda^m-1)(\lambda^{-m}-1)
=-\lambda^m(1-\lambda^{-m})^2
$$
改写，取绝对值得（24.5）。因 $\lambda^{-m}\to0$，得到第二个极限；取对数除以 $m$，得到第一个极限。若两根为负数，奇数次和偶数次的迹符号不同，但绝对值等式及极限不变。

例如取 $A=\begin{pmatrix}2&1\\1&1\end{pmatrix}$，有 $a=3$。$u_m$ 的初始值为 $2,3,7,18,47,123$，于是前五个 $\tau_m$ 是 $1,5,16,45,121$。这些是精确整数，不是浮点特征值计算得到的近似数；增长率才用 $\lambda=(3+\sqrt5)/2$ 表示。以第三个覆盖为例，$A^3=\begin{pmatrix}13&8\\8&5\end{pmatrix}$，故 $B_3$ 的元素最大公因数为四，$G_3\simeq(\mathbb Z/4)^2$。这表明挠群阶十六并不意味着存在一个十六阶生成元。

## 24.3 非双曲型：自由秩和周期变化

**定理 24.2（迹的其余情况）。** 设 $A\in SL_2(\mathbb Z)$ 且 $a=\operatorname{tr}A$，有以下分类。

- 若 $a=2$，写 $A=I+N$，$N^2=0$。当 $N=0$ 时所有覆盖有 $b_m=3,\tau_m=1$；当 $N\ne0$ 时所有覆盖有 $b_m=2,\tau_m=m d$，其中 $d$ 为 $N$ 元素的正最大公因数。
- 若 $a=-2$，写 $A=-I+N$，$N^2=0$。当 $m$ 为奇数时 $b_m=1,\tau_m=4$。当 $m$ 为偶数时，若 $N\ne0$，$b_m=2,\tau_m=m d$；若 $N=0$，$b_m=3,\tau_m=1$。
- 若 $|a|<2$，则 $a=-1,0,1$，$A$ 的阶分别为三、四、六。因而 $b_m,\tau_m$ 是周期序列，且 $A^m=I$ 时 $b_m=3,\tau_m=1$。

**证明。** 当 $a=2$，Cayley–Hamilton 给 $(A-I)^2=0$，于是二项式展开简化为 $A^m=I+mN$。若 $N\ne0$，非零二阶幂零矩阵秩一，$B_m=mN$ 的 Smith 非零因子为 $m d$；若 $N=0$，所有 $B_m$ 全零。第一种情形成立。

当 $a=-2$，$(A+I)^2=0$，故 $A=-I+N=-(I-N)$，得到 $A^m=(-1)^m(I-mN)$。偶数次给 $B_m=-mN$，与上一段同理。奇数次给 $B_m=-2I+mN$，由于 $\operatorname{tr}N=\det N=0$，其行列式恒为四，于是（24.2）给 $b_m=1,\tau_m=4$。

当 $a=-1$，特征等式为 $A^2+A+I=0$，乘 $A-I$ 得 $A^3=I$，且 $A\ne I$，故阶恰为三。$a=0$ 时 $A^2=-I$，故阶四。$a=1$ 时 $A^2-A+I=0$，乘 $A+I$ 得 $A^3=-I$，故 $A^6=I$ 而阶不是一、二或三，恰为六。于是 $A^m$ 及 Smith 余核按相应周期重复。

因此在整个非双曲型情形中，$\tau_m$ 至多线性增长，$\log\tau_m/m\to0$。只有双曲型才给上述正的指数增长率。这个结果针对 $SL_2(\mathbb Z)$ 的底圆循环覆盖，不应直接推广到任意三维流形所有有限覆盖。

## 24.4 某个覆盖次数整除另一个时，余群怎样嵌套

当 $n=qm$，$q$ 为正整数时，设
$$
P_{m,q}=I+A^m+A^{2m}+\cdots+A^{(q-1)m}.
$$
由有限几何级数恒等式，
$$
B_n=P_{m,q}B_m=B_mP_{m,q}.
\tag{24.7}
$$
这给出整数格的包含关系 $B_n\mathbb Z^2\subset B_m\mathbb Z^2$，所以有一个从 $G_n$ 到 $G_m$ 的满射 $[v]\mapsto[v]$；它对应覆盖映射在纤维的循环类上的作用（模型中纤维以恒等方式投回）。该满射在自由秩改变时仍成立，但不能从它直接断言有限挠子群也满射。

**定理 24.3（满秩时的两个有限余群）。** 若 $B_n$ 满秩，则 $B_m,P_{m,q}$ 也满秩，并有短正合列
$$
0\longrightarrow G_m\xrightarrow{[v]\mapsto[P_{m,q}v]}
G_n\xrightarrow{[v]\mapsto[v]}
\mathbb Z^2/P_{m,q}\mathbb Z^2\longrightarrow0 .
\tag{24.8}
$$
特别地，
$$
\tau_n=\tau_m|\det P_{m,q}| .
\tag{24.9}
$$
这里第一箭头与上面自然投回的满射是不同映射。

**证明。** （24.7）和满秩假设使两个因子均在 $\mathbb Q^2$ 上可逆。第一箭头良定义：改变 $v$ 为 $v+B_m w$ 会把像改变为 $P_{m,q}v+B_n w$，同一余类。若像为零，则 $P_{m,q}v=P_{m,q}B_m w$，由 $P_{m,q}$ 可逆知 $v=B_m w$，故它单射。第二箭头由 $B_n\mathbb Z^2\subset P_{m,q}\mathbb Z^2$ 良定义且满射；其核恰由所有 $P_{m,q}v$ 的余类组成，正是第一箭头的像。所有格商均有限，由短正合列取群阶，最后一项的阶是行列式绝对值，即得（24.9）。

例如 $m=1,q=2$，$P_{1,2}=I+A$。对于上面的迹三矩阵，$|\det(I+A)|=5$，首个挠阶为一，而第二个挠阶为五，吻合前面的递推。注意这是一个实际的整数格关系，并非只从两个近似指数值相除得到。

历史上更一般的循环覆盖同调增长与 Alexander 多项式、Mahler 测度相关，可参考 [Silver–Williams 的 Torsion numbers of augmented groups](https://arxiv.org/abs/math/0202197) 及 [Le 的 Homology torsion growth and Mahler measure](https://ems.press/journals/cmh/articles/12744)。这里的环面丛结论已由二阶矩阵直接证明，不依赖那些更广的增长定理。

## 习题

<div data-mb-exercise="ch24-ex01">

取 $A=\begin{pmatrix}2&1\\1&1\end{pmatrix}$。用递推（24.3）求 $\tau_6,\tau_7$，并用实际 $A^2-I,A^3-I$ 的 Smith 因子分别计算 $G_2,G_3$。

</div>

<div data-mb-exercise="ch24-ex02">

令 $A=\begin{pmatrix}-1&3\\0&-1\end{pmatrix}$。给出奇数与偶数 $m$ 时的 $G_m$，不仅计算挠阶；核对 $m=1,2,3,4$。

</div>

<div data-mb-exercise="ch24-ex03">

令 $A=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。逐步求 $m$ 模四各类的 $b_m,\tau_m,G_m$，说明为何行列式为零时挠阶不应设成零。

</div>

<div data-mb-exercise="ch24-ex04">

若 $B_n$ 满秩且 $n=qm$，将（24.8）的第一箭头与上文自然的覆盖投回满射 $G_n\to G_m$ 复合，证明结果在 $G_m$ 上正是乘以 $q$。说明为何不能在 $G_n$ 上反向复合就自动得到乘 $q$。

</div>

<div data-mb-exercise="ch24-ex05">

对双曲型 $A$ 的绝对值大于一的特征值 $\lambda$，由（24.5）证明 $\tau_m/|\lambda|^m$ 与一的绝对差不超过 $2|\lambda|^{-m}+|\lambda|^{-2m}$。若 $\lambda<-1$，分别判断奇数和偶数次这个比值大于还是小于一。

</div>
