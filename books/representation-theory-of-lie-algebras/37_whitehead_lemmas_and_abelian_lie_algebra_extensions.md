# 第三十七章　Whitehead 引理为何让阿贝尔理想的 Lie 代数扩张裂开

上一章证明迹零矩阵代数在非平凡系数上的全次数消失，但平凡系数仍可能留下三次类。要理解一般有限维系数的一、二次消失，还需单独分析平凡系数的二次闭链。我们将交错双线性型借迹配对翻译为普通导子，随后把这两个低次消失结论用到一个实际的代数构造：给定一个商 Lie 代数和一个阿贝尔理想，从任意线性截面拼出的括号如何变回标准半直积。

## 37.1　平凡系数的一、二次上同调

设 $\mathfrak g=\mathfrak{sl}_n(\mathbb C)$，$n\ge2$。第六章已说明它是完满的，即 $[\mathfrak g,\mathfrak g]=\mathfrak g$。在平凡系数 $\mathbb C$ 上，一次闭链 $\lambda$ 满足 $d\lambda(x,y)=-\lambda([x,y])=0$，所以 $\lambda=0$，立即有 $H^1(\mathfrak g,\mathbb C)=0$。二次闭链则不是简单的零函数：它们可能非零，只是能够写成某个一次余边界。

**引理 37.1（用迹配对从二次闭链得到导子）。** 令 $B(x,y)=\operatorname{tr}(xy)$。若 $\beta\in C^2(\mathfrak g,\mathbb C)$ 为闭链，定义唯一线性算子 $D:\mathfrak g\to\mathfrak g$ 使
$$
 \beta(x,y)=B(Dx,y).
 \tag{37.1}
$$
则 $D$ 是导子，即 $D[x,y]=[Dx,y]+[x,Dy]$。

**证明。** $B$ 非退化保证 $D$ 存在且唯一。$\beta$ 交错给 $B(Dx,y)=-B(x,Dy)$。将 (37.1) 代入平凡系数三次微分，
$$
 0=(d\beta)(x,y,z)
   =-B(D[x,y],z)+B(D[x,z],y)-B(D[y,z],x).
$$
借 $D$ 关于 $B$ 斜对称及 $B$ 的括号不变性，后两项分别变为 $B([x,Dy],z)$、$B([Dx,y],z)$。因此 $B(D[x,y]-[Dx,y]-[x,Dy],z)=0$ 对任意 $z$ 成立，故得到导子恒等式。$\square$

伴随表示的不变向量是中心。迹零矩阵的中心为零：与全部对角迹零矩阵交换迫使矩阵为对角，与全部 $E_{ij}$ 交换又迫使各对角元相等，此时迹零即矩阵为零。因此推论 36.3 给 $H^1(\mathfrak g,\mathfrak g)=0$。导子恰是伴随模中的一次闭链，因为 (36.1) 的度一公式正是导子条件。于是存在 $t\in\mathfrak g$ 使 $D(x)=[x,t]$。令 $a=-t$，则 $D(x)=[a,x]$。由迹配对不变性，
$$
 \beta(x,y)=B([a,x],y)=B(a,[x,y]).
$$
它恰为一次上链 $\lambda(x)=-B(a,x)$ 的余边界，因为 $d\lambda(x,y)=-\lambda([x,y])$。故 $H^2(\mathfrak g,\mathbb C)=0$。注意导子的内性和标量二次闭链的余边界性是两步不同的计算。

**定理 37.2（迹零矩阵代数的两个 Whitehead 引理）。** 对任何有限维复 $\mathfrak{sl}_n$-模 $V$，
$$
 H^1(\mathfrak{sl}_n,V)=H^2(\mathfrak{sl}_n,V)=0 .
$$

**证明。** 在平凡系数已证。对一般 $V$，用 (36.5)，低次上同调恰为对应平凡系数低次上同调与不变向量空间的张量积，故全为零。$\square$

经典 Whitehead 引理适用于特征零下更一般的半单 Lie 代数，参阅 [MIT Lie Groups and Lie Algebras I & II 讲义](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=98)；我们在此完整证明的是本书 A 型的有限维复模版本，不主张上述消失对任意系数、正特征或含非半单部分的代数成立。

## 37.2　把阿贝尔理想扩张化为一个二次闭链

先对任意有限维复 Lie 代数 $\mathfrak g$ 及有限维 $\mathfrak g$-模 $V$，考虑短正合列
$$
 0\longrightarrow V\longrightarrow\mathfrak e
   \xrightarrow{\pi}\mathfrak g\longrightarrow0,
 \tag{37.2}
$$
其中 $V$ 在 $\mathfrak e$ 内是阿贝尔理想，即 $[V,V]=0$。给定 $\mathfrak g$ 的线性截面 $s:\mathfrak g\to\mathfrak e$（$\pi s=I$），定义 $\rho(x)v=[s(x),v]$。这不依赖截面，因为两截面的差在 $V$ 中、与 $v$ 的括号为零。Jacobi 恒等式给
$$
 [\rho(x),\rho(y)]v=[[s(x),s(y)],v]=[s([x,y]),v],
$$
后一等号利用括号差属于阿贝尔理想。因此这正定义了 $\mathfrak g$ 在 $V$ 上的模作用；在 (37.2) 中要求它与给定作用一致。

截面不保持括号的缺陷为
$$
 c_s(x,y)=[s(x),s(y)]-s([x,y])\in V .
 \tag{37.3}
$$
它交错且双线性。在 Jacobi 恒等式中代入 $s(x),s(y),s(z)$ 并将内层括号写成 $s([y,z])+c_s(y,z)$，三个 $s([x,[y,z]])$ 的循环和相消；余项为
$$
 \sum_{\mathrm{cyc}(x,y,z)}
    \big(\rho(x)c_s(y,z)+c_s(x,[y,z])\big)=0 .
$$
这正是 (36.1) 的 $dc_s=0$。如果另选截面 $s'=s+t$，$t:\mathfrak g\to V$ 线性，则
$$
 c_{s'}(x,y)=c_s(x,y)+\rho(x)t(y)-\rho(y)t(x)-t([x,y])
             =c_s(x,y)+(dt)(x,y).
 \tag{37.4}
$$
进而得到截面无关的类 $[c_s]\in H^2(\mathfrak g,V)$。

**定理 37.3（阿贝尔理想扩张的分类与裂开）。** 在给定 $\mathfrak g,V$ 和模作用的情形，按固定理想与商上的恒等同构识别的阿贝尔理想扩张，恰由 $H^2(\mathfrak g,V)$ 分类，而且扩张裂开当且仅当该类为零。

**证明。** 反向从任意二次闭链 $c$ 出发，在向量空间 $\mathfrak g\oplus V$ 上定义
$$
 [(x,u),(y,v)]_c=([x,y],\rho(x)v-\rho(y)u+c(x,y)).
 \tag{37.5}
$$
前者分量满足原 Lie 代数的 Jacobi 恒等式，后者的 Jacobi 中，含一个 $V$ 分量的项由表示关系相消，含两个或三个 $V$ 分量的项为零，余下就是 $dc$ 的循环表达式，所以它是 Lie 括号。理想 $\{0\}\oplus V$ 阿贝尔、投影商为 $\mathfrak g$，并实现该作用。每个扩张借线性截面与 (37.5) 同构，子空间识别 $(x,u)\mapsto s(x)+u$ 直接保持括号公式。

若 $c'=c+dt$，映射 $(x,u)\mapsto(x,u+t(x))$ 从括号 $c'$ 的模型到括号 $c$ 的模型保持括号：右边括号的第二项比原式多 $\rho(x)t(y)-\rho(y)t(x)$，而映射后的结果多 $dt(x,y)+t([x,y])$，两者相等。反之任何固定理想和商的线性同构必为这种形状，因此等价恰是相差余边界。若 $[c]=0$，可使 $c+dt=0$，新截面为 Lie 代数同态，称扩张裂开；此时 (37.5) 成为半直积括号。若扩张裂开，选 Lie 代数截面就给 $c=0$，反向亦然。$\square$

由定理 37.2，若 $\mathfrak g=\mathfrak{sl}_n$，任意这样的有限维阿贝尔理想扩张都裂开。这里只要求理想自身阿贝尔，不要求所有括号都为零；其在商上的作用可以非平凡。一般非阿贝尔可解理想的 Levi 分解需要额外归纳及证明，不从本章的阿贝尔情形直接宣称。

## 37.3　裂开后，不同的 Lie 代数截面怎样相关

固定一种裂开 $\mathfrak e=\mathfrak g\ltimes V$、标准截面 $s_0(x)=(x,0)$。另一线性截面必形如
$$
 s_b(x)=(x,b(x))
$$
且它保持括号当且仅当 $db=0$，这是 (37.4) 在 $c=0$ 时的条件。因此 Lie 代数截面构成一次闭链的仿射空间。若 $H^1(\mathfrak g,V)=0$，每个这样的 $b$ 必为 $b(x)=\rho(x)u$。

取 $w\in V$，$\operatorname{ad}_{(0,w)}(x,v)=(0,-\rho(x)w)$，其平方为零。故
$$
 F_w=I+\operatorname{ad}_{(0,w)}
$$
是 Lie 代数自同构，逆为 $I-\operatorname{ad}_{(0,w)}$：展开括号后线性修正由导子恒等式匹配，而两个修正值的括号落在阿贝尔理想内为零。$F_w$ 固定理想与商。作用到截面时
$$
 F_w s_0(x)=(x,-\rho(x)w).
$$
因此取 $w=-u$，即将标准截面送到 $s_b$。这证明若 $\mathfrak g=\mathfrak{sl}_n$，所有裂开截面皆在这类来自阿贝尔理想的内自同构下互相共轭。若 $V$ 含不变向量，$u$ 只模不变向量唯一；共轭所需的自同构本身不因此改变。

举一个中央扩张例子。对 $\mathfrak{sl}_2$ 的平凡一维系数，给任意二次闭链，其在标准基上的值为 $c(E,F)=a,c(H,E)=b,c(H,F)=c_0$。取一次上链
$$
 \lambda(H)=-a,\qquad \lambda(E)=-b/2,\qquad
 \lambda(F)=c_0/2 .
$$
由标准括号直接得 $d\lambda=c$，故将截面换成 $s-\lambda$ 即裂开。这是抽象存在性在三个坐标中的完整求解。对一维中央理想，作用平凡，$H^1=0$ 还使合法的裂开截面实际上唯一；对非平凡模则可能有许多截面，但它们的差只来自系数向量的作用。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 在 $\mathfrak{sl}_2$ 平凡系数中央扩张中，若 $c(E,F)=3,c(H,E)=4,c(H,F)=-6$，求一个修正的一次上链 $\lambda$ 及裂开截面。为什么这个截面唯一？

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 对 $\mathfrak{sl}_2$ 的自然模 $V$，记标准基向量为 $e_1,e_2$，取 $t(E)=e_1,t(F)=t(H)=0$。计算三对基向量上的 $dt$，并在括号由 $c=dt$ 定义的扩张中写出将它裂开的截面。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 在 $\mathfrak{sl}_2\ltimes\mathbb C^2$ 中，取 $u=e_1+2e_2$。写出截面 $s_b$（$b(x)=xu$）在 $E,F,H$ 上的值，并说明哪个来自阿贝尔理想的内自同构把标准截面送到它。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 设 $\mathfrak g=\mathbb C^2$ 为二维交换 Lie 代数，$V=\mathbb C$ 为平凡模，定义 $c(e_1,e_2)=1$。证明由 (37.5) 给出的三维 Lie 代数扩张不裂开，并辨认它的括号。这与 Whitehead 引理是否矛盾？

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 若 $\mathfrak g=\mathfrak{sl}_n$，$\dim V=m$ 且 $\dim V^\mathfrak g=q$，证明任意给定的阿贝尔理想扩张的 Lie 代数截面集合为维数 $m-q$ 的仿射空间。求固定一个截面的 $w\in V$ 对应自同构 $F_w$ 的条件。

</div>
