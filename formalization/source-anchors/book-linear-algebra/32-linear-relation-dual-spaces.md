# #h-15efb0f06f157bad 代数对偶线性关系的四个基本空间


本页登记《线性代数》命题 166.3。原章版本、行号与内容指纹见配套索引。

命题 #h-c127515b94b5490b（对偶关系的四个基本空间）：设 $X,Y$ 为同一域上的有限维向量空间，$R\subseteq X\oplus Y$ 是从 $X$ 到 $Y$ 的线性关系。令 $D_R,I_R$ 分别为 $R$ 在 $X,Y$ 上的投影像，令 $K_R=\{x:(x,0)\in R\}$、$M_R=\{y:(0,y)\in R\}$。对于从 $Y^*$ 到 $X^*$ 的代数对偶关系
$$
R^\vee=\{(\eta,\xi):\xi(x)=\eta(y)\text{ 对每个 }(x,y)\in R\},
$$
有
$$
D_{R^\vee}=M_R^\circ,\qquad I_{R^\vee}=K_R^\circ,\qquad
K_{R^\vee}=I_R^\circ,\qquad M_{R^\vee}=D_R^\circ.
$$
这里 $U^\circ$ 是 $U$ 在所在空间的代数对偶中的湮灭子。

证明：记 $f:R\to X$、$g:R\to Y$ 为两个投影。对 $\eta\in Y^*$，存在 $\xi\in X^*$ 使 $\xi\circ f=\eta\circ g$ 当且仅当 $\eta\circ g$ 湮灭 $\ker f$。反向由下降到投影像后延拓线性泛函得出。由于 $g(\ker f)=M_R$，得到第一条等式。交换两个投影并将配对等式反向，得到第二条。分别令 $\xi=0$ 和 $\eta=0$，配对条件依次化为湮灭 $I_R$ 与湮灭 $D_R$，给出其余两条等式。
