# #h-14e97116c23e025f 复合线性关系的维数


本页登记《线性代数》定理 166.2。原章版本、行号与内容指纹见配套索引。

定理 #h-7e7a5e6a0224a020（复合线性关系的维数）：设 $X,Y,Z$ 是同一域上的有限维向量空间，$R\subseteq X\oplus Y$、$S\subseteq Y\oplus Z$ 是线性关系。令 $I_R,D_S$ 分别为 $R$ 在 $Y$ 上的值域与 $S$ 在 $Y$ 上的定义域，令 $M_R=\{y:(0,y)\in R\}$、$K_S=\{y:(y,0)\in S\}$。则
$$
\dim(S\circ R)=\dim R+\dim S-\dim(I_R+D_S)-\dim(M_R\cap K_S).
$$

证明：中间坐标差映射 $f:R\oplus S\to Y$ 将 $((x,y),(y',z))$ 送到 $y-y'$，像为 $I_R+D_S$，且其核由配对相同中间向量给出，与实际三元组匹配空间 $T_{R,S}$ 自然同构。匹配空间上的映射 $p(x,y,z)=(x,z)$ 的像为 $S\circ R$，它的核由 $y\mapsto(0,y,0)$ 与 $M_R\cap K_S$ 线性同构。两次秩—零化度给出
$$
\dim(S\circ R)+\dim(I_R+D_S)+\dim(M_R\cap K_S)=\dim R+\dim S.
$$
从这个等式分别扣除匹配约束和共同中间方向的维数，即得原公式。
